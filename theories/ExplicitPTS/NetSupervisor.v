From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetGates NetCircuit NetVerifier NetPhysicalCircuit NetNativeRules NetBootFields NetSourceApplication PRAMGeneratorMachine.
Import ListNotations.
Inductive tag:=WordList|BitList|StartCopy|Copied|Counted|Normalized|Computed|UseCopy|UseCount|UseWidth|MadeFields|MadeSource|UseFields|ParsePorts|ParseExtra|ParseTape|ParseEnd|MadeProgram|Announce.
Inductive signal:=result_value|bit_failure|tree_head(h:head)|result_code.
Inductive next:=balance|copy_input|copied|counted_value|normalized|computed|count_input|trim_count|run_fields|fields|run_source|source|extra_field|tape_field|end_field|make_program|run_program|halt.
Definition inputs k:=match k with Counted|Normalized|UseCount|UseWidth|MadeFields|MadeSource|UseFields|ParsePorts|MadeProgram=>1|ParseExtra=>2|ParseTape=>3|ParseEnd=>4|_=>0 end.
Definition children h:=match h with result_value|result_code=>1|bit_failure=>0|tree_head x=>arity x end.
Definition shape k:=match k with counted_value|normalized|count_input|trim_count|run_fields|fields|run_source|source|run_program=>2|extra_field=>3|tape_field|make_program=>4|end_field=>5|_=>1 end.
Definition rule k h:option(next*list tree):=let a:=Wire 0 in let b:=Wire 1 in let u:=Wire 2 in let v:=Wire 3 in let z:=Wire 4 in
 match k,h with WordList,result_value|BitList,result_value=>Some(balance,[a])|BitList,bit_failure=>Some(halt,[Nil])|StartCopy,result_value=>Some(copy_input,[a])
 |Copied,result_value=>Some(copied,[a])|Counted,result_value=>Some(counted_value,[b;a])|Normalized,result_value=>Some(normalized,[b;a])|Computed,result_value=>Some(computed,[a])
 |UseCopy,tree_head C=>Some(count_input,[a;b])|UseCount,result_value=>Some(trim_count,[b;a])|UseWidth,result_value=>Some(run_fields,[b;Cell(Cell a Nil)Nil])
 |MadeFields,result_value=>Some(fields,[b;a])|MadeSource,result_value=>Some(source,[b;a])|UseFields,result_value=>Some(run_source,[b;Cell a Nil])
 |ParsePorts,tree_head C=>Some(extra_field,[u;a;b])|ParseExtra,tree_head C=>Some(tape_field,[u;v;a;b])|ParseTape,tree_head C=>Some(end_field,[u;v;z;a;b])
 |ParseEnd,tree_head E=>Some(make_program,[a;b;u;v])|MadeProgram,result_code=>Some(run_program,[b;a])|Announce,result_value=>Some(halt,[a])|_,_=>None end.
Definition symbols:=[WordList;BitList;StartCopy;Copied;Counted;Normalized;Computed;UseCopy;UseCount;UseWidth;MadeFields;MadeSource;UseFields;ParsePorts;ParseExtra;ParseTape;ParseEnd;MadeProgram;Announce].
Definition signs:=[result_value;bit_failure;result_code]++map tree_head heads.
Lemma finite k h:In k symbols /\In h signs.
Proof. split;[destruct k;cbn;tauto|unfold signs;destruct h;apply in_or_app;try(left;cbn;tauto);right;apply in_map,all_heads]. Qed.
Definition valid k h:=match rule k h with Some(o,args)=>(conserved(flat_map wires args)(seq 0(children h+inputs k))&&(fold_right Nat.add 0(map agents args)<=?4))&&(length args=?shape o)|None=>true end.
Lemma table:forallb(fun k=>forallb(valid k)signs)symbols=true. Proof. vm_compute;reflexivity. Qed.
Theorem linear k h o args:rule k h=Some(o,args)->Permutation(flat_map wires args)(seq 0(children h+inputs k)) /\fold_right Nat.add 0(map agents args)<=4 /\length args=shape o.
Proof. intro R;destruct(finite k h)as [A B];pose proof(proj1(forallb_forall _ _)table k A)as P;pose proof(proj1(forallb_forall _ _)P h B)as E;unfold valid in E;rewrite R,!Bool.andb_true_iff,Nat.leb_le,Nat.eqb_eq in E;destruct E as [[I J] L];auto using conservation. Qed.
Inductive field:=data(t:tree)|program(p:code).
Definition lift x y:=match x,y with data a,data b=>data(Cell a b)|_,_=>data Nil end.
Fixpoint plug env t:=match t with Wire i=>nth i env(data Nil)|Cell a b=>lift(plug env a)(plug env b)|_=>data t end.
Inductive state:=outer(s:NetVerifier.state)|look_extra(raw ps rest:tree)|look_tape(raw ps extra rest:tree)|look_end(raw ps extra tape tail:tree).
Definition resume a mode c g fs:=match g,fs with
 |balance,[data t]=>Some(outer(Balanced t))|copy_input,[data t]=>Some(outer(Machine CopyRaw(Begin(Op Copy)t)))
 |copied,[data t]=>Some(outer(At CopyRaw t))|counted_value,[data x;data t]=>Some(outer(At(NetVerifier.Counted x)t))|normalized,[data x;data t]=>Some(outer(At(Trimmed x)t))
 |computed,[data t]=>Some(outer(At Verdict t))|count_input,[data raw;data again]=>Some(outer(Machine(NetVerifier.Counted raw)(Begin(Op CountInput)again)))
 |trim_count,[data raw;data t]=>Some(outer(Machine(Trimmed raw)(External One(cell_operation Normalize t))))
 |run_fields,[data raw;data env]=>Some(outer(generate Parameters raw(boot_params c)env))|run_source,[data raw;data env]=>Some(outer(generate Source raw(source_job a mode)env))
 |fields,[data raw;data t]=>Some(outer(Generated Parameters raw t))|source,[data raw;data t]=>Some(outer(Generated Source raw t))
 |extra_field,[data raw;data ps;data rest]=>Some(look_extra raw ps rest)|tape_field,[data raw;data ps;data e;data rest]=>Some(look_tape raw ps e rest)
 |end_field,[data raw;data ps;data e;data tape;data tl]=>Some(look_end raw ps e tape tl)|make_program,[data raw;data ps;data e;data tape]=>Some(outer(Compile raw(Start ps e tape)))
 |run_program,[data raw;program p]=>Some(outer(Machine Verdict(Begin p raw)))|halt,[data x]=>Some(outer(Halt x))|_,_=>None end.
Definition fire a m c k h args:=match rule k h with Some(o,fs)=>resume a m c o(map(plug args)fs)|None=>None end.
Definition on_value a m c k t aux:=fire a m c k result_value(data t::map data aux).
Definition on_tree a m c k t aux:=match NetWords.inspect t with Some(h,ch)=>fire a m c k(tree_head h)(map data(ch++aux))|None=>None end.
Definition receive a m c site t:=match site with CopyRaw=>on_value a m c Copied t []|NetVerifier.Counted raw=>on_value a m c Counted t [raw]
 |Trimmed raw=>on_value a m c Normalized t [raw]|Verdict=>on_value a m c Computed t []end.
Definition arrival a m c s:=match s with
 |outer(FromWords(Answer t))=>on_value a m c WordList t []|outer(FromBits Rejected)=>fire a m c BitList bit_failure []|outer(FromBits(Pack(Answer t)))=>on_value a m c BitList t []
 |outer(Balanced t)=>on_value a m c StartCopy t []|outer(Machine k(Return t))=>receive a m c k t|outer(At CopyRaw t)=>on_tree a m c UseCopy t []
 |outer(At(NetVerifier.Counted raw)t)=>on_value a m c UseCount t [raw]|outer(At(Trimmed raw)t)=>on_value a m c UseWidth t [raw]|outer(At Verdict t)=>on_value a m c Announce t []
 |outer(Generate Parameters raw(done t))=>on_value a m c MadeFields t [raw]|outer(Generate Source raw(done t))=>on_value a m c MadeSource t [raw]
 |outer(Generated Parameters raw t)=>on_value a m c UseFields t [raw]|outer(Generated Source raw t)=>on_tree a m c ParsePorts t [raw]
 |look_extra raw ps t=>on_tree a m c ParseExtra t [raw;ps]|look_tape raw ps e t=>on_tree a m c ParseTape t [raw;ps;e]|look_end raw ps e tape t=>on_tree a m c ParseEnd t [raw;ps;e;tape]
 |outer(Compile raw(Ready p))=>fire a m c MadeProgram result_code[program p;data raw]|_=>None end.
