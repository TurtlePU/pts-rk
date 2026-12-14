(** For a sort-classified body the classifier cut is generated from typing.
    A physical link fixes the other two outputs by cross-model functionality. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticOperationLeaves
 ArithmeticSubstitutionCrossModel ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachRaw Require Endpoint.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachPrincipal Require PhysicalCuts.
From ManuscriptPricedDeletion Require Pick SmallTable Physical Leaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation cut:=Computation.cut.
Lemma retarget G W R u x y z (row:derives G(cut W R u x y))(eq:derives G(Eq y z)):derives G(cut W R u x z).
Proof.
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;u;x;y]);[|exact row].
 exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Theorem from_link G W R V H L K CW CR PW PH degree annotation k a tail i B F X S d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (arg:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(hit:derives G(DegreeProgram.link PW PH degree
 (TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))(a 11)(a 12)(a 13)(a 14)(Succ Zero)))
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))(body_sort:derives G(Eq(a 8)(TypingProgram.sort i)))
 (target:derives G(Eq(a 8)(a 15)))(s:le G(a 13)B)(l:le G(a 14)B)(type_size:le G(a 8)B)
 (budget:SmallTable.budget G F X S B(a 10)(a 5)d h)(use:Physical.consume G a B X S d h Z):derives G Z.
Proof.
 pose(physical:=PhysicalCuts.from_link G PW PH CW CR CW CR degree _ _ _ _ _ _ (a 3)(a 6)annotation(a 7)
  raw raw(reflexive _ _)pass hit(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply(Endpoint.from_pairs G V H W R L K(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)(a 11)(a 12)Z
  (Models.raw source)(Models.six source)(Models.labels source)body arg).
 intros J f m P u v T table rows.
 pose proof(m _ physical)as original;rewrite PhysicalCuts.both_ren in original.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose(cmp:=ArithmeticSubstitutionCrossModel.unique J (rn f(ManuscriptReachRaw.Endpoint.width V W L)) P (rn f CW)(rn f CR) Zero).
 pose(left:=and_left _ _ _ rows);pose(rest:=and_right _ _ _ rows).
 pose(mark:=and_left _ _ _ rest);pose(typecut:=and_right _ _ _ rest).
 pose(cs:=retarget _ _ _ _ _ _ _ left(cmp _ _ _ _ table rw left(and_left _ _ _ original))).
 pose(cm:=retarget _ _ _ _ _ _ _ mark(cmp _ _ _ _ table rw mark(and_right _ _ _ original))).
 pose proof(m _ body_sort)as eq;cbn [rename_formula]in eq;unfold TypingProgram.sort in eq;rewrite ArithmeticArgumentPruning.unary_rename in eq.
 assert(sc:derives J(cut(rn f(ManuscriptReachRaw.Endpoint.width V W L))P(rn f(a 11))(TypingProgram.sort(rn f i))T)).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;rn f(a 11);rn f(a 8);T]);[|exact typecut].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,(eq_reflexivity _ _,tt)))). }
 pose(ty:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ table sc).
 pose(ct:=retarget _ _ _ _ _ _ _ typecut(transitivity _ _ _ _ ty(transitivity _ _ _ _ (symmetry _ _ _ eq)(m _ target)))).
 pose proof(m _ body)as b;rewrite Computation.old_body_ren in b.
 pose proof(m _ arg)as operand;rewrite Computation.old_operand_ren in operand.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 eapply(Physical.from_cuts J _ _ _ _ _ _ _ _ k(act f a)(rn f tail)(rn f B)(rn f F)(rn f X)(rn f S)(rn f d)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ m source)b operand table cs cm ct key(m _ s)(m _ l)
  (m _ (left_equality _ _ _ _ target type_size))(Pick.move _ _ _ _ _ _ _ _ _ _ _ m budget)).
 intros I g mv p q recv pair cls trace height;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (Supply.join _ _ _ _ _ m mv)p q recv).
 - unfold Pick.pair,mapped in pair|-*;rewrite !rename_term_comp in pair;exact pair.
 - unfold mapped in cls;rewrite !rename_term_comp in cls;exact cls.
 - unfold mapped in trace;rewrite !rename_term_comp in trace;exact trace.
 - rewrite !rename_term_comp in height;exact height.
Qed.
Print Assumptions from_link.
