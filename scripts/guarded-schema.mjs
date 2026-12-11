// Neutral completion workload: format recognition, guarded blocks and field values.
// Named shapes. The small ones are the completion plan fixtures under
// crates/ir-text/tests/fixtures/guarded-schema/ (the zoo test keeps them current);
// `rehearsal` is the large-program rehearsal: format dispatch on a field value,
// a global splice, format-level self-admission decided by H, nested blocks
// conditioned on parent-admitted payload and parent task output, and coupled
// existence latches, at fieldcut scale. `staged` keeps every task off its own
// trigger and adds pre-classification lookup tasks; `callbacks` gives each task
// its own results and returns scheduling descriptors (`tasks`). The staged
// field-keyed twin is the complete-observation reference.
const small = {sets:2,depth:2,fanout:2,stmts:2,fieldcut:1};
// `verified` drops term_holds' circular engaged() premise (every accepted
// interpretation already implies engaged()); with `expected` and only
// `accepted_field` designated it is the verified lowering of the pair.
// `readers` makes the existence latches read guard, seeds and links through
// derived copies. Their values are available as split candidates for the
// latch ring. Availability guards can be exercised by separate lowerings.
// The expected-field pair: one format, one nested block, H settling
// `accepted_field` and `format_recognized`; with `expected` a declared field
// stays expected on a message whose own value fails its format, so it can
// still be inspected. No task outputs: a block task writing the field its own
// format's term reads would close a second loop through recognition.
const tiny = {sets:1,depth:1,fanout:1,stmts:1,fieldcut:1,valid:1,outs:0};
export const presets = {
  'valid-small': {...small,valid:1},
  'expected-field-tiny-off': {...tiny},
  'expected-field-tiny': {...tiny,expected:1},
  'expected-field-small': {...small,valid:1,expected:1},
  'existence-small': {...small,valid:1,existence:3},
  'ambiguous-small': {...small},
  'rehearsal-small': {...small,payload:1,existence:3,couple:1},
  'rehearsal-staged-small': {...small,payload:1,existence:3,couple:1,staged:1},
  'rehearsal-tasks-small': {...small,payload:1,existence:3,couple:1,staged:1,callbacks:1},
  'rehearsal-medium': {sets:32,depth:2,fanout:5,stmts:3,triggers:1,fieldcut:1,payload:1,existence:16,couple:1},
  'rehearsal': {sets:275,depth:2,fanout:5,stmts:3,triggers:1,fieldcut:1,payload:1,existence:16,couple:1},
  'rehearsal-tasks-medium': {sets:32,depth:2,fanout:5,stmts:3,triggers:1,fieldcut:1,payload:1,existence:16,couple:1,staged:1,callbacks:1},
};
export function guardedSchema(options = {}) {
  const cfg = {sets: 8, depth: 2, fanout: 5, stmts: 3, triggers: 1, values: 2, reads: 1,
    outs: 5, splice: 25, self: 50, impossible: 0, wide: 0, double: 0, odd: 0, typecut: 0, fieldcut: 0, decoycut: 0, presence: 0, formulacut: 0, valid: 0, expected: 0, verified: 0, existence: 0, payload: 0, couple: 0, readers: 0, staged: 0, callbacks: 0, ...options};
  for (const [key, value] of Object.entries(cfg)) {
    if (!Number.isSafeInteger(value) || value < 0) throw Error(`invalid guarded-schema ${key}`);
  }
  if (!cfg.sets || !cfg.depth || !cfg.fanout || !cfg.values || !cfg.reads || cfg.splice > 100 || cfg.self > 100 || cfg.impossible > 1 || cfg.wide > 1 || cfg.double > 1 || cfg.odd > 1 || cfg.typecut > 1 || cfg.fieldcut > 1 || cfg.decoycut > 1 || cfg.presence > 1 || cfg.formulacut > 1 || cfg.valid > 1 || cfg.expected > 1 || cfg.verified > 1 || cfg.payload > 1 || cfg.couple > 1 || cfg.readers > 1 || (cfg.readers && !cfg.existence) || cfg.callbacks > 1 || cfg.staged > 1 || (cfg.staged && !(cfg.typecut || cfg.fieldcut)) || (cfg.staged && !(cfg.payload || cfg.valid)) || (cfg.callbacks && !cfg.outs) || (cfg.couple && !cfg.existence) || (cfg.decoycut && !(cfg.typecut || cfg.fieldcut)) || (cfg.typecut && cfg.fieldcut)) throw Error('invalid guarded-schema shape');
  const widths = cfg.blocks === undefined
    ? Array.from({length:cfg.depth},(_,d)=>cfg.fanout ** (d+1))
    : Array.from({length:cfg.depth},(_,d)=>Math.floor(cfg.blocks/cfg.depth)+(d<cfg.blocks%cfg.depth?1:0));
  if (widths.some(n=>!Number.isSafeInteger(n)||n<1)) throw Error('fixed blocks must cover every depth');
  const nested = widths.reduce((a,b)=>a+b,0), count = cfg.sets*(nested+1)+1;
  if (count > 200000) throw Error('guarded-schema generation exceeds 200000 blocks');
  cfg.blocks = nested;
  cfg.elements ??= Math.max(cfg.sets+1,Math.ceil(count*4/9));
  cfg.tasks ??= Math.max(1,Math.ceil(cfg.elements/4));
  if (!cfg.elements || !cfg.tasks) throw Error('elements and tasks must be positive');
  // Staged mode (with payload or valid conditions, which read no task-written
// element field): no task feeds its own trigger. Formats' term fields are
  // written by no block task and expected by no nested block, so recognition
  // depends on tasks only through a per-format lookup task, triggered by the
  // message's format tag before classification. It reads the term field's raw
  // values and writes a lookup field that a second term statement reads.
  const terms=new Set(Array.from({length:cfg.sets},(_,f)=>f%cfg.elements));
  const others=Array.from({length:cfg.elements},(_,e)=>e).filter(e=>!cfg.staged||!terms.has(e));
  if(!others.length) throw Error('staged mode needs elements outside the term fields');
  const outElement=(t,o)=>others[(t*cfg.outs+o)%others.length];
  const lookups=cfg.staged?Array.from({length:cfg.sets},(_,f)=>`lookup_${f}`):[];
  const lines = [];
  const add = x=>lines.push(x);
  const constants = (sort, names) => {add(`sort ${sort};`); if(names.length)add(`const ${names.join(',')}: ${sort};`);};
  const names=(prefix,n)=>Array.from({length:n},(_,i)=>`${prefix}${i}`);
  constants('Format',names('format_',cfg.sets));
  constants('Block',['global',...names('block_',count-1)]);
  // Payload mode: every block with children gets its own payload field and its
  // own task with one output field; children's conditions read those.
  const parentIds=[];
  if(cfg.payload) {
    let id=0;
    for(let f=0;f<cfg.sets;f++) {
      let level=[id++];
      for(let d=0;d<cfg.depth;d++) {
        const next=[];
        for(let j=0;j<widths[d];j++) next.push(id++);
        parentIds.push(...level);
        level=next;
      }
    }
  }
  constants('Element',['type_field',...names('element_',cfg.elements),...parentIds.flatMap(b=>[`payload_${b}`,`taskout_${b}`]),...lookups]);
  constants('Value',[...names('tag_',cfg.sets),...Array.from({length:cfg.elements},(_,e)=>names(`value_${e}_`,cfg.values)).flat(),...parentIds.flatMap(b=>[...names(`pv_${b}_`,cfg.values),...names(`ov_${b}_`,cfg.values)]),...lookups.flatMap((_,f)=>names(`lv_${f}_`,cfg.values))]);
  constants('Statement',names('statement_',cfg.sets + cfg.sets*nested*cfg.stmts + lookups.length));
  constants('Task',[...names('task_',cfg.tasks),...parentIds.map(b=>`ptask_${b}`),...names('ltask_',lookups.length)]);
  constants('Output',[...names('output_',cfg.tasks*cfg.outs),...parentIds.map(b=>`pout_${b}`),...names('lout_',lookups.length)]);
  add(`relation format_root(f:Format,b:Block);
relation format_statement(f:Format,c:Statement);
relation leaf(f:Format);
relation block_parent(b:Block,p:Block);
relation statement_block(c:Statement,b:Block);
relation statement_element(c:Statement,e:Element);
relation statement_value(c:Statement,v:Value);
relation block_expected(b:Block,e:Element);
relation block_task(b:Block,t:Task);
relation task_output(t:Task,o:Output,e:Element);
relation compared(e:Element,v:Value);
relation result_candidate(e:Element,v:Value);
relation candidate(e:Element,v:Value);
candidate(E,V) :- compared(E,V);
input observed_value(e:Element,v:Value) within candidate;
${cfg.callbacks ? `relation task_candidate(t:Task,e:Element,v:Value);
task_candidate(T,E,V) :- task_output(T,O,E),compared(E,V);
input task_result(t:Task,e:Element,v:Value) within task_candidate;` : "input result_value(e:Element,v:Value) within result_candidate;"}
relation accepted_field(e:Element);
accepted_field(type_field);
accepted_field(E) :- block_expected(B,E),block_active(B);${cfg.expected ? "\naccepted_field(E) :- block_expected(_,E),accepted_field(E),!recognized();" : ""}
relation element_value(e:Element,v:Value);
element_value(E,V) :- observed_value(E,V),accepted_field(E);
element_value(E,V) :- written_value(E,V);
relation element_present(e:Element);
element_present(E) :- element_value(E,V);
relation written_value(e:Element,v:Value);
${cfg.callbacks ? "written_value(E,V) :- task_output(T,O,E),task_active(T),task_result(T,E,V);" : "written_value(E,V) :- computes(E),result_value(E,V);"}
relation computes(e:Element);
computes(E) :- task_output(T,O,E),task_active(T);
relation task_active(t:Task);
task_active(T) :- block_task(B,T),block_active(B);
relation statement_satisfied(c:Statement);
statement_satisfied(C) :- statement_element(C,E),statement_value(C,V),element_value(E,V)${cfg.presence ? ",element_present(E)" : ""};
relation term_holds(f:Format);
term_holds(F) :- ${cfg.verified ? "" : "engaged(),"}format_statement(F,C),statement_satisfied(C),type_matches(F);
relation type_matches(f:Format);
relation format_recognized(f:Format);
format_recognized(F) :- term_holds(F)${cfg.typecut || cfg.fieldcut ? ",type_accept(F)" : ""};
relation engaged();
engaged() :- format_recognized(F);
relation block_active(b:Block);
block_active(B) :- format_root(F,B),format_recognized(F)${cfg.impossible ? ",control_present()" : ""};
block_active(global) :- engaged(),global_guard()${cfg.impossible ? ",control_present()" : ""};${cfg.impossible ? "\nrelation control_present();" : ""}
relation global_guard();
global_guard() :- element_value(type_field,V);
relation recognized();
recognized() :- leaf(F),format_recognized(F)${cfg.existence ? ",!blocked()" : ""};
relation violated(c:Statement);
violated(C) :- statement_block(C,B),block_active(B),!statement_satisfied(C);
assumption unique_observed: at_most_one(${cfg.fieldcut ? "scalar_observed" : "observed_value"},group_by:(e));
assumption unique_results: ${cfg.callbacks ? "at_most_one(task_result,group_by:(t,e))" : "at_most_one(result_value,group_by:(e))"};
obligation no_violations: empty(violated);
verification checks {semantics:completion;hypothesis:recognized;decisions:[${cfg.wide ? "format_recognized,accepted_field,written_value,violated,task_active" : "format_recognized,accepted_field"}${cfg.presence ? ",presence_ready" : ""}${cfg.formulacut ? ",formula_selected,formula_profile" : ""}];assumptions:[unique_observed,unique_results${cfg.existence ? ",one_guard" : ""}];obligations:[no_violations];}`);
  // Existence control: per latch an odd cycle (lx :- left, !lz; lz :- lx, right)
  // with an ungrouped seed on each atom. W (at most one guard per latch) breaks
  // the cycle in every world, so every world has one interpretation; outside W
  // (both guards, no seed) it has none. lx, lz and blocked() all vary across
  // W and every producer fires alone in some world, so forcing proves no
  // constant and no body literal implies another (nothing to prune); an
  // existence cover must name the open guard of every latch (2^k cubes). A
  // local split on the left guard settles each latch in place. blocked() joins
  // the latches to C(H); where it holds, H is false (a rejection).
  if(cfg.existence) {
    constants('Latch',names('latch_',cfg.existence));
    add(`sort Side; const left,right: Side;
relation latch(l:Latch); relation side(s:Side); side(left); side(right);
relation guard_slot(l:Latch,s:Side); guard_slot(L,S) :- latch(L),side(S);
input guard(l:Latch,s:Side) within guard_slot;
input seed_x(l:Latch) within latch; input seed_z(l:Latch) within latch;
assumption one_guard: at_most_one(guard,group_by:(l));
relation lx(l:Latch); relation lz(l:Latch);
${cfg.readers ? `relation guard_on(l:Latch,s:Side); guard_on(L,S) :- guard(L,S);
relation seeded_x(l:Latch); seeded_x(L) :- seed_x(L);
relation seeded_z(l:Latch); seeded_z(L) :- seed_z(L);
lx(L) :- guard_on(L,left),!lz(L); lx(L) :- seeded_x(L);
lz(L) :- lx(L),guard_on(L,right); lz(L) :- seeded_z(L);` : `lx(L) :- guard(L,left),!lz(L); lx(L) :- seed_x(L);
lz(L) :- lx(L),guard(L,right); lz(L) :- seed_z(L);`}
relation blocked(); blocked() :- lz(L);`);
    for(let l=0;l<cfg.existence;l++)add(`latch(latch_${l});`);
    // Coupled latches: a ring of positive lz edges, each behind an input link,
    // joins the latches into one component. Without H, rings change the
    // interpretations: they add self-supported ones (lz true around the ring)
    // and replace others (an lz seeded on one latch makes its linked
    // predecessor's lz true). Under H, blocked() is false, so every lz is and
    // every ring body is false: the H-models are unchanged.
    if(cfg.couple) {
      add(`relation next_latch(l:Latch,n:Latch); input link(l:Latch) within latch;
${cfg.readers ? "relation linked(l:Latch); linked(L) :- link(L);\nlz(L) :- linked(L),next_latch(L,N),lz(N);" : "lz(L) :- link(L),next_latch(L,N),lz(N);"}`);
      for(let l=0;l<cfg.existence;l++)add(`next_latch(latch_${l},latch_${(l+1)%cfg.existence});`);
    }
  }
  // Presence read in addition to a value read, with a derived alternative that
  // closes an odd loop. Removing the implied conjunct cuts that edge, retaining
  // the producer and every completion model. One independent copy per format.
  if(cfg.presence) add(`input presence_value(f:Format);
relation has_presence(f:Format);
relation presence_ready(f:Format);
has_presence(F) :- presence_value(F);
has_presence(F) :- leaf(F),!presence_ready(F);
presence_ready(F) :- presence_value(F),has_presence(F);`);
  // Neither raw bit settles this XOR term. Its true/false formula partition
  // cuts the cross-guard loop in both children, preserving all input messages.
  if(cfg.formulacut) add(`input formula_left(f:Format);
input formula_right(f:Format);
relation formula_term(f:Format);
formula_term(F) :- formula_left(F),!formula_right(F);
formula_term(F) :- !formula_left(F),formula_right(F);
relation formula_selected(f:Format);
relation formula_profile(f:Format);
formula_selected(F) :- formula_term(F),formula_profile(F);
formula_profile(F) :- leaf(F),!formula_term(F),!formula_selected(F);`);
  if(cfg.fieldcut) {
    add(`relation scalar(e:Element); relation scalar_observed(e:Element,v:Value); scalar_observed(E,V) :- scalar(E),observed_value(E,V); relation format_tag(f:Format); scalar(type_field);`);
    for(let e=0;e<cfg.elements;e++)add(`scalar(element_${e});`);
    for(const l of lookups)add(`scalar(${l});`);
    for(const b of parentIds)add(`scalar(payload_${b});scalar(taskout_${b});`);
    for(let f=0;f<cfg.sets;f++)add(`format_tag(format_${f}) :- observed_value(type_field,tag_${f});`);
  }
  if(cfg.typecut || cfg.fieldcut) add(`${cfg.typecut ? "input format_tag(f:Format) exactly_one(group_by:());" : ""}
relation type_accept(f:Format);
relation type_ready(f:Format);
relation other_type(f:Format);
other_type(F) :- leaf(F),!format_tag(F);
type_accept(F) :- format_tag(F);
type_accept(F) :- other_type(F),type_ready(F)${cfg.decoycut ? ",cyclic_guard(F)" : ""};
type_ready(F) :- other_type(F);
type_ready(F) :- format_tag(F),!type_accept(F)${cfg.decoycut ? ",cyclic_guard(F)" : ""};`);
  // A catch-all input is upstream only through the type cycle. Pinning it
  // cannot cut that cycle; pinning the format value can.
  if(cfg.decoycut) add(`sort Auxiliary; const other,unused: Auxiliary;
input catch_all(v:Auxiliary) at_most_one(group_by:()); relation cyclic_guard(f:Format);
cyclic_guard(F) :- type_accept(F),catch_all(other);
cyclic_guard(F) :- type_accept(F),!catch_all(other);`);
  for(let e=0;e<cfg.elements;e++) for(let v=0;v<cfg.values;v++)add(`compared(element_${e},value_${e}_${v});`);
  for(let t=0;t<cfg.tasks;t++) for(let o=0;o<cfg.outs;o++) {
    add(`task_output(task_${t},output_${t*cfg.outs+o},element_${outElement(t,o)});`);
  }
  add('result_candidate(E,V) :- task_output(T,O,E),compared(E,V);');
  const globalFields = new Set(Array.from({length:Math.floor(cfg.elements*cfg.splice/100)},(_,i)=>i));
  let b=0,c=cfg.sets;
  for(let f=0;f<cfg.sets;f++) {
    const root=b++, e=f%cfg.elements;
    add(`leaf(format_${f});format_root(format_${f},block_${root});format_statement(format_${f},statement_${f});
statement_element(statement_${f},element_${e});statement_value(statement_${f},value_${e}_0);
compared(type_field,tag_${f});type_matches(format_${f}) :- ${cfg.typecut || cfg.fieldcut ? `format_tag(format_${f})` : `element_value(type_field,tag_${f})`};`);
    if(f*100<cfg.sets*cfg.self) { globalFields.delete(e);add(`block_expected(block_${root},element_${e});`); }
    else globalFields.add(e);
    // A direct type-guarded splice and the profile both supply this field.
    // The profile implies the type guard through unchanged term equations.
    // Its producer can therefore be pruned without assuming accepted_field.
    if(cfg.double) add(`accepted_field(element_${e}) :- type_matches(format_${f});`);
    let parents=[root];
    for(let d=0;d<cfg.depth;d++) {
      const next=[];
      for(let j=0;j<widths[d];j++) {
        const id=b++, parent=parents[j%parents.length]; next.push(id);
        add(`block_parent(block_${id},block_${parent});relation $condition_${id}();
block_active(block_${id}) :- block_active(block_${parent}),$condition_${id}();`);
        // Valid mode: conditions read only the type field (always accepted, read
        // once), so no block admits the fields its own condition reads; the
        // remaining loop is format-level self-admission, which H decides.
        const tests=cfg.payload
          ? [`element_value(payload_${parent},pv_${parent}_${id%cfg.values})`]
          : cfg.valid
          ? [`element_value(type_field,tag_${(id+f+1)%cfg.sets})`]
          : Array.from({length:cfg.reads},(_,k)=>{
          const x=(id*7+k*11)%cfg.elements;return `element_value(element_${x},value_${x}_${(id+k)%cfg.values})`;
        });
        add(`$condition_${id}() :- ${tests.join(',')};`);
        // Payload mode: or the parent's task wrote the expected value.
        if(cfg.payload) add(`$condition_${id}() :- element_value(taskout_${parent},ov_${parent}_${(id+1)%cfg.values});`);
        // A deterministic mix of shared terms and absence guards; no random seed.
        if(!cfg.valid && !cfg.payload && id%5===0) add(`$condition_${id}() :- term_holds(format_${(f+1)%cfg.sets});`);
        if(!cfg.valid && !cfg.payload && id%7===0) add(`$condition_${id}() :- !element_present(element_${(id*7)%cfg.elements});`);
        for(let k=0;k<cfg.stmts;k++) {
          const x=others[(id*3+k)%others.length];
          add(`statement_block(statement_${c},block_${id});statement_element(statement_${c},element_${x});statement_value(statement_${c},value_${x}_${k%cfg.values});block_expected(block_${id},element_${x});`); c++;
        }
        for(let k=0;k<cfg.triggers;k++) add(`block_task(block_${id},task_${(id+k)%cfg.tasks});`);
      }
      parents=next;
    }
  }
  // Known odd-cycle explanation control: a guarded negative self-edge, next to
  // the ordinary positive/even cycles. It is deliberately not a valid lowering.
  if(cfg.odd) add('accepted_field(element_0) :- type_matches(format_0), !accepted_field(element_0);');
  for(const e of [...globalFields].sort((a,b)=>a-b)) add(`block_expected(global,element_${e});`);
  // Payload fields: admitted by their block alone; the block's own task writes
  // its output field (a result candidate through task_output and compared).
  for(const b of parentIds) {
    add(`block_expected(block_${b},payload_${b});block_task(block_${b},ptask_${b});task_output(ptask_${b},pout_${b},taskout_${b});`);
    for(let v=0;v<cfg.values;v++) add(`compared(payload_${b},pv_${b}_${v});compared(taskout_${b},ov_${b}_${v});`);
  }
  if(cfg.staged) {
    add('relation lookup_task(t:Task,f:Format);\ntask_active(T) :- lookup_task(T,F),format_tag(F);');
    lookups.forEach((l,f)=>{
      add(`lookup_task(ltask_${f},format_${f});task_output(ltask_${f},lout_${f},${l});format_statement(format_${f},statement_${c});statement_element(statement_${c},${l});statement_value(statement_${c},lv_${f}_0);`);
      for(let v=0;v<cfg.values;v++) add(`compared(${l},lv_${f}_${v});`);
      c++;
    });
  }
  // Callback mode: each task has its own results, `task_result(T,E,V)` for its
  // output elements, and the workspace write is derived per writer. Elements
  // with several writers share no result atom, so each result has one producer.
  // With at most one active writer per element, or writers whose values agree,
  // `written_value` equals the field-keyed lowering's (`result_value(E,V)`
  // visible when any writer applies). Descriptors come from the same records
  // as the rules: the guard is `task_active(T)`, a payload block's task reads
  // the payload's values and presence, and the results are every
  // `task_candidate(T,E,V)`.
  const tasks=[];
  if(cfg.callbacks) {
    const values=e=>Array.from({length:cfg.values},(_,v)=>`value_${e}_${v}`);
    for(let t=0;t<cfg.tasks;t++) {
      const elements=[...new Set(Array.from({length:cfg.outs},(_,o)=>outElement(t,o)))].sort((a,b)=>a-b);
      tasks.push({key:`task_${t}`,when:['task_active',[`task_${t}`]],arguments:[],
        results:elements.flatMap(e=>values(e).map(v=>['task_result',[`task_${t}`,`element_${e}`,v]]))});
    }
    for(const b of parentIds) tasks.push({key:`ptask_${b}`,when:['task_active',[`ptask_${b}`]],
      arguments:[...Array.from({length:cfg.values},(_,v)=>['element_value',[`payload_${b}`,`pv_${b}_${v}`]]),['element_present',[`payload_${b}`]]],
      results:Array.from({length:cfg.values},(_,v)=>['task_result',[`ptask_${b}`,`taskout_${b}`,`ov_${b}_${v}`]])});
    lookups.forEach((l,f)=>{
      const e=f%cfg.elements;
      tasks.push({key:`ltask_${f}`,when:['task_active',[`ltask_${f}`]],
        arguments:Array.from({length:cfg.values},(_,v)=>['observed_value',[`element_${e}`,`value_${e}_${v}`]]),
        results:Array.from({length:cfg.values},(_,v)=>['task_result',[`ltask_${f}`,l,`lv_${f}_${v}`]])});
    });
  }
  return {source:lines.join('\n')+'\n',tasks,shape:{...cfg,totalBlocks:count,nestedBlocks:cfg.sets*nested,conditionSites:cfg.sets*nested,statementRows:cfg.sets*nested*cfg.stmts}};
}
