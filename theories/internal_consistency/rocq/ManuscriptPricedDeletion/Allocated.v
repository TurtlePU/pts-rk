(** Principal deletion on the exact outputs of a flag-one degree pass. The
    shortened classifier and compact trace model are chosen by the deduction. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticSubstitutionCrossModel
 ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRaw Require Endpoint.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachPrincipal Require PhysicalCuts.
From ManuscriptPricedDeletion Require Pick Physical Formation Leaves Ledger Rows.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cut:=Computation.cut.
Local Abbreviation raw_width:=ManuscriptReachRaw.Endpoint.width.
Theorem from_link G W R V H L K CW CR PW PH degree annotation k a tail d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(hit:derives G(DegreeProgram.link PW PH degree
 (TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))(a 11)(a 12)(a 13)(a 14)(Succ Zero)))
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))(sizes:Ledger.inputs G a d h)
 (use:forall J f,moves G J f->forall p T S q,Rows.result J p(act f a)T(rn f d)(rn f h)S q->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(physical:=PhysicalCuts.from_link G PW PH CW CR CW CR degree _ _ _ _ _ _ (a 3)(a 6)annotation(a 7)
  raw raw(reflexive _ _)pass hit(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply(ManuscriptReachRaw.Endpoint.from_pairs G V H W R L K(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)(a 10)(a 11)(a 12)Z
  (Models.raw source)(Models.six source)(Models.labels source)body operand).
 intros J f m P u v T table rows.
 pose proof(m _ physical)as original;rewrite PhysicalCuts.both_ren in original.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose(cmp:=ArithmeticSubstitutionCrossModel.unique J (rn f(raw_width V W L)) P (rn f CW)(rn f CR) Zero).
 pose(left:=and_left _ _ _ rows);pose(rest:=and_right _ _ _ rows).
 pose(mark:=and_left _ _ _ rest);pose(typecut:=and_right _ _ _ rest).
 pose(cs:=Formation.retarget _ _ _ _ _ _ _ left(cmp _ _ _ _ table rw left(and_left _ _ _ original))).
 pose(cm:=Formation.retarget _ _ _ _ _ _ _ mark(cmp _ _ _ _ table rw mark(and_right _ _ _ original))).
 pose proof(m _ body)as b;rewrite Computation.old_body_ren in b.
 pose proof(m _ operand)as arg;rewrite Computation.old_operand_ren in arg.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose(z:=Rows.assign(act f a)T).
 assert(all:derives J(Computation.old_cuts (rn f(raw_width V W L)) P z)) by exact(and_intro _ _ _ cs(and_intro _ _ _ cm typecut)).
 assert(paid:Ledger.inputs J z(rn f d)(rn f h)).
 { destruct(Ledger.move _ _ _ _ _ _ m sizes);constructor;assumption. }
 eapply(Rows.from_cuts J _ _ _ _ _ _ _ P k z(rn f tail)(rn f d)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ m source)b arg table all key paid).
 intros I g mv p S q result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (Supply.join _ _ _ _ _ m mv)p(rn g T)S q).
 destruct result as [dst pair cls store tr bound full labels family].
 unfold Pick.pair,z,Rows.assign,mapped in pair;cbn beta iota in pair.
 unfold z,Rows.assign,mapped in cls,tr,full,labels,family;cbn beta iota in cls,tr,full,labels,family.
 repeat rewrite rename_term_comp in pair.
 repeat rewrite rename_term_comp in cls.
 repeat rewrite rename_term_comp in store.
 repeat rewrite rename_term_comp in tr.
 repeat rewrite rename_term_comp in bound.
 repeat rewrite rename_term_comp in full.
 repeat rewrite rename_term_comp in labels.
 repeat rewrite rename_term_comp in family.
 constructor;[exact dst|exact pair|exact cls|exact store|exact tr|exact bound|exact full|exact labels|exact family].
Qed.
Print Assumptions from_link.
