(** Reflexivity, reduction, symmetry and transitivity operate on actual
    substituted endpoints. The midpoint is computed once and shared. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticCallArguments ArithmeticSubstitutionFunctionality ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptSignedSubstitution Require Export Data.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Definition regs (xs:list term)i:=nth i xs Zero.
Definition branch i:=forall G e a n k z x y, data G e i a->derives G(Eq(a 0)(Succ n))->derives G(active e n k z)->
 derives G(cut e k z(component i a 2)x)->derives G(cut e k z(component i a 3)y)->
 derives G(answer e(Write.tag i)n(component i a 1)x y).
Lemma depth_in G e n k z(F:derives G(setup e))(A:derives G(active e n k z)):derives G(Le n(e 6)).
Proof. eapply transitive;[exact(Payment.within _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _ A)))|exact(get _ _ compact_cuts F)]. Qed.
Lemma depth_eq G W R n m t(E:derives G(Eq n m))(S:derives G(sc W R n t)):derives G(sc W R m t).
Proof. exact(ArithmeticFactTransport.transport G R (Succ W) Scope [n;t][m;t](E,(eq_reflexivity _ _,tt)) S). Qed.
Ltac small n A F L R:=
 intros [|[|[|[|[|[|j]]]]]];first[exact(depth_in _ _ _ _ _ F A)|exact(Payment.within _ _ _ _ _ 3 L)|
 exact(Payment.within _ _ _ _ _ 3 R)|apply zero|destruct j;apply zero].
Ltac sole_child h:=intros [|i] q member0;cbn[jobs nth_error]in member0;[injection member0 as <-;exact h|destruct i;discriminate].
Ltac none:=intros i q member0;destruct i;discriminate.
Theorem reflexive_case:branch EquationProgram.refl.
Proof.
 intros G e a n k z x y D E A L R;pose(F:=funded D).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique G _ _ k z(a 1)x y(get _ _ cuts F)L R).
 eapply endpoints;[apply eq_reflexivity|exact eq|].
 pose(b:=regs[n;x]);change(derives G(answer e(Write.tag EquationProgram.refl)(b 0)(component EquationProgram.refl a 1)
 (component EquationProgram.refl b 2)(component EquationProgram.refl b 3))).
 eapply(Replay.build _ _ _ _ b F(old_key _ _ _ _ D));[small 2 A F L R|none|].
 pose(s:=and_left _ _ _(scopes _ _ _ F(top D))).
 exact(and_intro _ _ _ (after _ _ _ _ _ _ _ F A (depth_eq _ _ _ _ _ _ E s)L)(eq_reflexivity _ _)).
Qed.
Theorem reduce_case:branch EquationProgram.reduce.
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D);pose(b:=regs[n;Zero;x;y]).
 pose(h:=recursive _ _ _ _ 0 _ _ _ _ _ _ D eq_refl E A L R).
 apply(Replay.build G e EquationProgram.reduce a b F(old_key _ _ _ _ D));[small 4 A F L R|sole_child h|apply eq_reflexivity]. Qed.
Theorem sym_case:branch EquationProgram.sym.
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D);pose(b:=regs[n;Zero;y;x]).
 pose(h:=recursive _ _ _ _ 0 _ _ _ _ _ _ D eq_refl E A R L).
 apply(Replay.build G e EquationProgram.sym a b F(old_key _ _ _ _ D));[small 4 A F L R|sole_child h|apply eq_reflexivity]. Qed.
Lemma trans_at G e a n k z x t y (D:data G e EquationProgram.trans a)(E:derives G(Eq(a 0)(Succ n)))
 (A:derives G(active e n k z))(L:derives G(cut e k z(a 3)x))(M:derives G(cut e k z(a 4)t))(R:derives G(cut e k z(a 5)y)):
 derives G(answer e true n(component EquationProgram.trans a 1)x y).
Proof. pose(F:=funded D);pose(b:=regs[n;Zero;Zero;x;t;y]).
 pose(l:=recursive _ _ _ _ 0 _ _ _ _ _ _ D eq_refl E A L M);pose(r:=recursive _ _ _ _ 1 _ _ _ _ _ _ D eq_refl E A M R).
 apply(Replay.build G e EquationProgram.trans a b F(old_key _ _ _ _ D)).
 - intros [|[|[|[|[|[|j]]]]]];first[exact(depth_in _ _ _ _ _ F A)|apply zero|
   exact(Payment.within _ _ _ _ _ 3 L)|exact(Payment.within _ _ _ _ _ 3 M)|exact(Payment.within _ _ _ _ _ 3 R)|destruct j;apply zero].
 - intros [|[|j]] q hit;cbn[jobs nth_error]in hit;try(destruct j;discriminate);injection hit as <-;[exact l|exact r].
 - apply eq_reflexivity. Qed.
Theorem trans_case:branch EquationProgram.trans.
Proof. intros G e a n k z x y D E A L R;pose(F:=funded D).
 pose(old:=and_left _ _ _(subproof D 0 _ eq_refl)).
 pose(mid:=and_right _ _ _(scopes _ _ _ F old)).
 eapply(compute G e n k z(a 4)_ F A(depth_eq _ _ _ _ _ _ E mid));intros J f m t sub.
 rewrite answer_ren,component_ren.
 pose proof(m _ A)as A';rewrite active_ren in A'. pose proof(m _ L)as l;pose proof(m _ R)as r;unfold cut in l,r;rewrite fact_rename in l,r.
 exact(trans_at J(act(rn f)e)(act(rn f)a)(rn f n)(rn f k)(rn f z)(rn f x)t(rn f y)(copied _ _ _ _ _ _ m D)(m _ E)A' l sub r). Qed.
Print Assumptions trans_case.
