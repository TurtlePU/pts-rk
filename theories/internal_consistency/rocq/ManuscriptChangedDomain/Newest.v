(** In D.A' the zero lookup names shifted A'. Reverse the lifted physical
    domain equality and apply the original conversion to this variable. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptFormationGraph Require CutCollect CutEmit CutState RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticLookupConstructors
 ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticShiftScope ArithmeticContextSerialization
 ArithmeticSerializationBounds ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr W R tag xs:=(fact R(Succ W)tag xs).
Local Abbreviation ans G e j h:=(derives G(CutState.answer e j h)).
Definition fresh:=unary TVar(nc 0).
Inductive step:=extend|variable|reverse|convert.
Definition op s:=match s with extend=>RuleGraph.extend|variable=>RuleGraph.variable|
 reverse=>RuleGraph.symmetry|convert=>RuleGraph.conversion end.
(** d,D,n,ds,A,A',alpha,i,shifted A,shifted A'. *)
Definition fields s(v:env):list term:=let E:=ext(v 1)(v 5) in
 match s with
 |extend=>[v 0;v 1;v 2;v 3;v 5;v 6;v 7]
 |variable=>[v 3;E;Succ(v 2);Zero;nc 0;Zero;v 9]
 |reverse=>[v 3;E;Succ(v 2);Zero;v 8;v 9;U(v 6)]
 |convert=>[v 3;E;Succ(v 2);Zero;fresh;v 9;v 8;v 6;v 7] end.
Definition regs s v i:=nth i(fields s v)Zero.
Definition label s v:=RuleGraph.label(op s)(regs s v).
Record input G W R (v:env):Type:=Input {
 dnum:derives G(rr W R Natural[v 0;v 2]); ctx:derives G(rr W R Context[v 2;v 1]);
 snum:derives G(rr W R Natural[v 3;Succ(v 2)]);
 old:derives G(rr W R Scope[v 2;v 4]);new:derives G(rr W R Scope[v 2;v 5]);
 grade:derives G(rr W R Natural[v 6;v 7])
}.
Local Ltac pay v small room:=
 eapply transitive;[|exact room];
 match goal with |-derives ?ctx(Le ?x (Workspace.price ?b))=>
 let t:=eval cbn [ArithmeticScopeConstructors.leaf_tag] in x in
 let p:=eval pattern v in t in lazymatch p with ?shape ?wire=>exact(Workspace.pay ctx(shape Var)v b ltac:(vm_compute;lia)small)end end.
Lemma fits G C s v (small:Workspace.small G v C):Workspace.small G(regs s v)(Workspace.price C).
Proof.
 intros i;set(field:=regs s Var i).
 assert(fee:ArithmeticTermTowerBounds.height field<=256).
 { unfold field,regs;destruct s;cbn [fields];do 9(destruct i as [|i];[try(vm_compute;lia)|]);destruct i;vm_compute;lia. }
 pose(cost:=Workspace.pay G field v C fee small).
 replace(regs s v i)with(subst_term v field);[exact cost|].
 unfold field,regs;destruct s;cbn[fields];do 9(destruct i as [|i];[reflexivity|]);destruct i;reflexivity.
Qed.
Section Build.
Context {G W R C e v} (src:derives G(model W R(Succ W)))(inputs:input G W R v)
 (fund:derives G(CutCollect.available e))(width:le G W C)
 (small:Workspace.small G v C)(space:le G(Workspace.price C)(e 7))
 (ls:derives G(rr(e 5)(e 6)Shift[Zero;v 4;v 8]))
 (rs:derives G(rr(e 5)(e 6)Shift[Zero;v 5;v 9])).
Lemma guards s:derives G(RuleGraph.guard(e 5)(e 6)(op s)(regs s v)).
Proof.
 destruct inputs as [dn ctx ds A A' grade].
 pose(raw:=and_left _ _ _ fund).
 pose(syn:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(room:=transitive _ _ _ _ space(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))syn)).
 pose(wq:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G C)room)).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ k xs wq src raw).
 pose(A0:=copy _ _ A);pose(A1:=copy _ _ A');pose(g:=copy _ _ grade).
 assert(serial:le G(ArithmeticSerializationBounds.limit W)(e 5)).
 { pose(tmp:=Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>W) C ltac:(vm_compute;lia)(fun _=>width)).
   rewrite ArithmeticSerializationBounds.limit_subst in tmp;exact(transitive _ _ _ _ tmp room). }
 pose(cD:=ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ src raw serial ctx).
 assert(cx:derives G(rr(e 5)(e 6)Context[Succ(v 2);ext(v 1)(v 5)])).
 { apply ArithmeticContextConstructors.extension;[exact raw|exact(copy _ _ ctx)|exact A1|pay v small room]. }
 assert(z:derives G(rr(e 5)(e 6)Natural[nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact raw|].
   exact(transitive _ _ _ _ (Workspace.pay G(invoke Natural[Zero;Zero])v C ltac:(vm_compute;lia)small)room). }
 assert(l:derives G(rr(e 5)(e 6)Lookup[ext(v 1)(v 5);Zero;v 9])).
 { apply ArithmeticLookupConstructors.zero;[exact raw|exact cD|exact rs|pay v small room]. }
 assert(sc:derives G(rr(e 5)(e 6)Scope[Succ(v 2);v 8])).
 { apply(ArithmeticShiftScope.scope_shift _ _ _ _ _ _ _ raw A0 ls);pay v small room. }
 assert(sc':derives G(rr(e 5)(e 6)Scope[Succ(v 2);v 9])).
 { apply(ArithmeticShiftScope.scope_shift _ _ _ _ _ _ _ raw A1 rs);pay v small room. }
 assert(gr:derives G(rr(e 5)(e 6)Scope[Succ(v 2);U(v 6)])).
 { apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ _ raw g(eq_reflexivity _ _));pay v small room. }
 assert(var:derives G(rr(e 5)(e 6)Scope[Succ(v 2);fresh])).
 { apply(ArithmeticScopeConstructors.leaf _ true _ _ _ _ _ raw z(ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero _ _)));pay v small room. }
 destruct s;unfold RuleGraph.guard;
 cbn [op RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_extend
 ArithmeticCheckerRules.rule_variable ArithmeticCheckerRules.rule_symmetry ArithmeticCheckerRules.rule_conversion
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term regs fields nth].
 all:repeat first[assumption|solve[apply copy;assumption]|apply eq_reflexivity|apply and_intro].
Qed.
Lemma node s h(limit:le G(Succ h)(e 8))(children:CutCollect.occur G e h(RuleGraph.kids(op s)(regs s v))):
 ans G e(label s v)(Succ h).
Proof.
 eapply(CutEmit.replay _ _ _ _ _ _ fund(fun i=>transitive _ _ _ _ (fits _ _ _ _ small i)space)
 (reflexive _ _)limit(guards s));[|exact children].
 destruct s;try apply eq_reflexivity. apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply eq_reflexivity].
Qed.
Theorem from_lifted h (room:le G(Succ(Succ h))(e 8))
 (seed:ans G e(label extend v)h)
 (edge:ans G e(ej(v 3)(ext(v 1)(v 5))(v 8)(v 9)(U(v 6)))h):
 ans G e(tj(v 3)(ext(v 1)(v 5))fresh(v 8))(Succ(Succ h)).
Proof.
 pose(one:=ArithmeticCallBounds.forget_successor _ _ _ room).
 pose(principal:=node variable h one(Walk.cons_rows _ _ _ _ _ seed(Walk.nil_rows _ _ _))).
 pose(reverse':=node reverse h one(Walk.cons_rows _ _ _ _ _ edge(Walk.nil_rows _ _ _))).
 exact(node convert(Succ h)room(Walk.cons_rows _ _ _ _ _ principal
  (Walk.cons_rows _ _ _ _ _ reverse'(Walk.nil_rows _ _ _)))).
Qed.
End Build.
Print Assumptions from_lifted.
