// Neutral completion workload: format recognition, guarded blocks and field values.
// Named shapes. The small ones are the completion plan fixtures under
// crates/ir-text/tests/fixtures/guarded-schema/ (the zoo test keeps them current);
// `rehearsal` is the large-program rehearsal: format dispatch on a field value,
// a global splice, format-level self-admission decided by H, nested blocks
// conditioned on parent-admitted payload and parent task output, and coupled
// existence latches, at fieldcut scale.
const small = {sets:2,depth:2,fanout:2,stmts:2,fieldcut:1};
export const presets = {
  'valid-small': {...small,valid:1},
  'existence-small': {...small,valid:1,existence:3},
  'ambiguous-small': {...small},
  'rehearsal-small': {...small,payload:1,existence:3,couple:1},
  'rehearsal-medium': {sets:32,depth:2,fanout:5,stmts:3,triggers:1,fieldcut:1,payload:1,existence:16,couple:1},
  'rehearsal': {sets:275,depth:2,fanout:5,stmts:3,triggers:1,fieldcut:1,payload:1,existence:16,couple:1},
};
export function guardedSchema(options = {}) {
  const cfg = {sets: 8, depth: 2, fanout: 5, stmts: 3, triggers: 1, values: 2, reads: 1,
    outs: 5, splice: 25, self: 50, impossible: 0, wide: 0, double: 0, odd: 0, typecut: 0, fieldcut: 0, decoycut: 0, presence: 0, formulacut: 0, valid: 0, existence: 0, payload: 0, couple: 0, ...options};
  for (const [key, value] of Object.entries(cfg)) {
    if (!Number.isSafeInteger(value) || value < 0) throw Error(`invalid guarded-schema ${key}`);
  }
  if (!cfg.sets || !cfg.depth || !cfg.fanout || !cfg.values || !cfg.reads || cfg.splice > 100 || cfg.self > 100 || cfg.impossible > 1 || cfg.wide > 1 || cfg.double > 1 || cfg.odd > 1 || cfg.typecut > 1 || cfg.fieldcut > 1 || cfg.decoycut > 1 || cfg.presence > 1 || cfg.formulacut > 1 || cfg.valid > 1 || cfg.payload > 1 || cfg.couple > 1 || (cfg.couple && !cfg.existence) || (cfg.decoycut && !(cfg.typecut || cfg.fieldcut)) || (cfg.typecut && cfg.fieldcut)) throw Error('invalid guarded-schema shape');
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
  constants('Element',['type_field',...names('element_',cfg.elements),...parentIds.flatMap(b=>[`payload_${b}`,`taskout_${b}`])]);
  constants('Value',[...names('tag_',cfg.sets),...Array.from({length:cfg.elements},(_,e)=>names(`value_${e}_`,cfg.values)).flat(),...parentIds.flatMap(b=>[...names(`pv_${b}_`,cfg.values),...names(`ov_${b}_`,cfg.values)])]);
  constants('Statement',names('statement_',cfg.sets + cfg.sets*nested*cfg.stmts));
  constants('Task',[...names('task_',cfg.tasks),...parentIds.map(b=>`ptask_${b}`)]);
  constants('Output',[...names('output_',cfg.tasks*cfg.outs),...parentIds.map(b=>`pout_${b}`)]);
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
input result_value(e:Element,v:Value) within result_candidate;
relation accepted_field(e:Element);
accepted_field(type_field);
accepted_field(E) :- block_expected(B,E),block_active(B);
relation element_value(e:Element,v:Value);
element_value(E,V) :- observed_value(E,V),accepted_field(E);
element_value(E,V) :- written_value(E,V);
relation element_present(e:Element);
element_present(E) :- element_value(E,V);
relation written_value(e:Element,v:Value);
written_value(E,V) :- computes(E),result_value(E,V);
relation computes(e:Element);
computes(E) :- task_output(T,O,E),task_active(T);
relation task_active(t:Task);
task_active(T) :- block_task(B,T),block_active(B);
relation statement_satisfied(c:Statement);
statement_satisfied(C) :- statement_element(C,E),statement_value(C,V),element_value(E,V)${cfg.presence ? ",element_present(E)" : ""};
relation term_holds(f:Format);
term_holds(F) :- engaged(),format_statement(F,C),statement_satisfied(C),type_matches(F);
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
assumption unique_results: at_most_one(result_value,group_by:(e));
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
lx(L) :- guard(L,left),!lz(L); lx(L) :- seed_x(L);
lz(L) :- lx(L),guard(L,right); lz(L) :- seed_z(L);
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
lz(L) :- link(L),next_latch(L,N),lz(N);`);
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
    const e=(t*cfg.outs+o)%cfg.elements;
    add(`task_output(task_${t},output_${t*cfg.outs+o},element_${e});`);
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
          const x=(id*3+k)%cfg.elements;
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
  return {source:lines.join('\n')+'\n',shape:{...cfg,totalBlocks:count,nestedBlocks:cfg.sets*nested,conditionSites:cfg.sets*nested,statementRows:cfg.sets*nested*cfg.stmts}};
}
