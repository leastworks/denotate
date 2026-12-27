# Show the available commands.
default:
    @just --list

# Prepare the pinned Rust toolchain and both editors' dependencies.
setup: setup-den setup-test-dsl
    rustup toolchain install 1.93.0 --profile minimal --component rustfmt

# Install .den editor dependencies only when missing or changed; --force reinstalls.
[positional-arguments]
setup-den *args: _check-node
    @node scripts/ensure-editor-deps.mjs den "$@"

# Install test DSL editor dependencies only when missing or changed; --force reinstalls.
[positional-arguments]
setup-test-dsl *args: _check-node
    @node scripts/ensure-editor-deps.mjs test-dsl "$@"

# Build the .den server and VS Code client; prepares dependencies automatically.
build-den:
    npm run build --prefix editors/den

# Build the test DSL server and VS Code client; prepares dependencies automatically.
build-test-dsl:
    npm run build --prefix editors/test-dsl

# Run one Rust crate's tests; accepts additional Cargo test arguments.
[positional-arguments]
test-crate crate *args:
    cargo +1.93.0 test --locked -p "$@"

# Check setup/install caching without downloading dependencies.
test-tooling: _check-node
    node --test scripts/tests/*.test.mjs

# Check every Shipping News lesson and exercise.
test-shipping-news:
    cargo +1.93.0 test --locked -p denotate-ir-text --example check shipping_news
    cargo +1.93.0 test --locked -p denotate-ir-text --test completion_flow shipping_news

# Check the .den scorecard.
test-score-den:
    cargo +1.93.0 test --locked -p denotate-check-session --features test-support --example score_den

# Check the test DSL scorecard.
test-score-test-dsl:
    cargo +1.93.0 test --locked -p denotate-check-session --features test-support --example scorecard

# Check both scorecards' correctness (normal test profile; included in `verify`).
test-scorecards: test-score-den test-score-test-dsl

# Format all Rust crates.
fmt:
    cargo +1.93.0 fmt --all

# Check formatting without changing files.
fmt-check:
    cargo +1.93.0 fmt --all --check

# Run the verification gate without launching VS Code.
verify: test-crates test-scorecards test-den test-dsl-lsp test-dsl-extension test-zoo fmt-check

# Run the completion planner's gate: planner and checker plan questions, the
# completion suites, the plan CLI, the guarded-schema plan fixtures and formatting.
verify-planner:
    cargo +1.93.0 test --locked -p denotate-plan
    cargo +1.93.0 test --locked -p denotate-check completion_query
    cargo +1.93.0 test --locked -p denotate-ir-text --example plan --test completion_flow --test completion_precedence --test completion_classification --test completion_layer_one --test completion_plans --test completion_recorded --test completion_converge --test completion_planning --test completion_declarations --test guarded_schema_plans
    node --test --test-name-pattern='guarded schema plan' scripts/benchmark-tests/zoo.test.mjs
    cargo +1.93.0 fmt --all --check

# Run the installed VS Code smokes, one after the other.
verify-vscode: test-den-vscode test-dsl-vscode

# Test Rust/Salsa analysis, IR, concrete checking, the test DSL and instrumentation.
test-crates:
    cargo +1.93.0 test --locked --workspace --exclude denotate-lsp --exclude denotate-lsp-tests

# Re-score retained slice-6 paths on a program: FILE [--edit FILE] [--samples N] [--json FILE].
[positional-arguments]
score-test-dsl +args:
    cargo +1.93.0 run --release --locked -p denotate-check-session --features test-support --example scorecard -- "$@"

# Re-score explicit .den verifications: ROOT [--edit ROOT] [--samples N] [--json FILE].
[positional-arguments]
score-den +args:
    cargo +1.93.0 run --release --locked -p denotate-check-session --features test-support --example score_den -- "$@"

# Measure synthetic origin loading: FILES [ITEMS=100] [SOURCE_PADDING=0] [--long-line].
[positional-arguments]
bench-den-origins +args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example bench_origins -- "$@"

# Measure whole-program CNF size without BDDs or checking verdicts.
[positional-arguments]
measure-den-cnf +args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example measure_cnf -- "$@"

# Compare cold/warm/edited folding: ITEMS [VERIFICATIONS=4] [--ground-assumption] [--two-selections] [--no-retention].
[positional-arguments]
bench-den-fixed +args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example bench_fixed -- "$@"

# Stream phase memory and admission profiles; use --help for workload controls.
[positional-arguments]
bench-den-memory *args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example bench_memory -- "$@"

# Generate a Shipping News schema and profile the actual CLI; use --help for controls.
[positional-arguments]
bench-den-schema *args:
    cargo +1.93.0 build --locked --profile profiling -p denotate-ir-text --example check --example bench_schema
    target/profiling/examples/bench_schema "$@"

# Sample the .den CLI with samply and open the Firefox Profiler: ROOT [CHECK ARGS...].
[positional-arguments]
profile-den +args:
    @command -v samply >/dev/null || { echo "samply not found: brew install samply, or cargo install --locked samply" >&2; exit 1; }
    cargo +1.93.0 build --locked --profile profiling -p denotate-ir-text --example check
    samply record -- target/profiling/examples/check "$@" || echo "check exited with status $?" >&2

# Record the .den CLI without opening a viewer: OUT.json.gz ROOT [CHECK ARGS...]; view with `samply load OUT.json.gz`.
[positional-arguments]
profile-den-save out +args:
    @command -v samply >/dev/null || { echo "samply not found: brew install samply, or cargo install --locked samply" >&2; exit 1; }
    cargo +1.93.0 build --locked --profile profiling -p denotate-ir-text --example check
    out="$1"; shift; samply record --save-only --unstable-presymbolicate -o "$out" -- target/profiling/examples/check "$@" || echo "check exited with status $?" >&2

# Export one combined test DSL program: OUT_DIR FILE... [--without-origins].
[positional-arguments]
export-test-dsl +args:
    cargo +1.93.0 run --locked -p denotate-test-dsl --example export -- "$@"

# Build the .den editor and open FOLDER (relative to where you run just) in VS Code with it.
[positional-arguments]
edit-den folder: build-den
    code --extensionDevelopmentPath="{{justfile_directory()}}/editors/den" "$(cd "{{invocation_directory()}}" && cd "$1" && pwd)"

# Build the test DSL editor and open FOLDER in VS Code with it.
[positional-arguments]
edit-test-dsl folder: build-test-dsl
    code --extensionDevelopmentPath="{{justfile_directory()}}/editors/test-dsl" "$(cd "{{invocation_directory()}}" && cd "$1" && pwd)"

# Load and check a folder-rooted .den program: ROOT_FOLDER_OR_DEN.ROOT.
# Optimized build: real programs are much slower unoptimized.
[positional-arguments]
check-den +args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example check -- "$@"

# Experimental plain Boolean plan export: ROOT --verification NAME --output RELATION.
[positional-arguments]
plan-den +args:
    cargo +1.93.0 run --release --locked -p denotate-ir-text --example plan -- "$@"

# Experimental Rust task descriptors, plan export and callback interpretation.
plan-task-example:
    cargo +1.93.0 run --locked -p denotate-plan --example tasks

# Completion plan export and accept/reject reference interpretation.
plan-completion-example:
    cargo +1.93.0 run --locked -p denotate-plan --example completion

# Source-linked test DSL findings; also try mixed, requires-c or fixed.
demo-overlap mode="overlap":
    cargo +1.93.0 run --locked -p denotate-test-dsl --example overlap -- {{mode}}

# Parse actual test DSL text and lower it to IR; no semantic checking or editor.
parse-test-dsl file="crates/test-dsl/fixtures/overlapping-mappings.txt":
    cargo +1.93.0 run --locked -p denotate-test-dsl --example parse -- '{{file}}'

# Rewrite the test DSL corpus expectations from current behavior; review the diff.
update-test-dsl-expectations:
    UPDATE_EXPECTATIONS=1 cargo +1.93.0 test --locked -p denotate-test-dsl --lib corpus_programs_match_their_expectations

# Generate the .den parser only if needed; --force bypasses its local cache.
[positional-arguments]
generate-den *args: setup-den
    npm run generate --prefix editors/den -- "$@"

# Test .den parser generation caching and recovery.
test-den-generation: setup-den
    npm run test:generation --prefix editors/den

# Test Go to Origin navigation without launching VS Code.
test-den-origins: setup-den
    npm run test:origins --prefix editors/den

# Regenerate the committed test DSL parser with the pinned CLI.
generate-test-dsl: setup-den
    cd grammars/test-dsl && ../../editors/den/node_modules/.bin/tree-sitter generate

# Build the test DSL diagnostics server and exercise it over real LSP (no GUI).
test-dsl-lsp:
    cargo +1.93.0 build --locked -p denotate-test-dsl --bin test-dsl-lsp
    DENOTATE_LSP_COMMAND="{{justfile_directory()}}/target/debug/test-dsl-lsp" DENOTATE_LSP_ARGS='[]' cargo +1.93.0 test --locked -p denotate-lsp-tests --features test-dsl --test test_dsl

# Build the test DSL VS Code extension and check its package/example (no GUI).
test-dsl-extension:
    npm test --prefix editors/test-dsl

# Launch an isolated VS Code and test source-linked test DSL diagnostics.
test-dsl-vscode:
    DENOTATE_VSCODE_EXECUTABLE="${DENOTATE_VSCODE_EXECUTABLE:-/Applications/Visual Studio Code.app/Contents/MacOS/Code}" npm run test:vscode --prefix editors/test-dsl

# Build the .den editor, check the shared syntax manifest and run every shared LSP scenario.
test-den: setup-den
    npm test --prefix editors/den
    npm run test:lsp --prefix editors/den

# Check progress labels and output logging without launching an editor.
test-den-progress: setup-den
    npm run test:progress --prefix editors/den

# Launch an isolated VS Code with the .den editor extension under test.
test-den-vscode:
    DENOTATE_VSCODE_EXECUTABLE="${DENOTATE_VSCODE_EXECUTABLE:-/Applications/Visual Studio Code.app/Contents/MacOS/Code}" npm run test:vscode --prefix editors/den

# Measure real .den LSP round trips at three sizes; no timing pass/fail threshold.
bench-lsp:
    npm run build --prefix editors/den
    cargo +1.93.0 test --locked -p denotate-lsp-tests --test latency -- --ignored --nocapture --test-threads=1

[private]
_check-node:
    @node -e 'if (Number(process.versions.node.split(".")[0]) < 22) { console.error("Denotate needs Node 22+. Check node --version and your PATH."); process.exit(1); }'

# Sweep independent shape families; growth flags are advisory.
[positional-arguments]
bench-den-zoo *args:
    cargo +1.93.0 build --locked --profile profiling -p denotate-ir-text --example check --example bench_schema
    node scripts/bench-den-zoo.mjs "$@"

# Fitter, semantic path checks and a tiny real-CLI sweep (no timing thresholds).
test-zoo:
    cargo +1.93.0 build --locked -p denotate-ir-text --example check --example bench_schema
    node --test scripts/benchmark-tests/zoo.test.mjs
