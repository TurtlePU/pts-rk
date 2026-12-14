(** The marked link fixes the full and label outputs; the original paired
    judgments generate a classifier cut in the same scratch raw model. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSubstitutionCrossModel.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptReachSetup Require Models.
From ManuscriptReachPrincipal Require PhysicalCuts.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRaw Require Endpoint.
From ManuscriptPricedDeletion Require Rows Ledger Formation.
From ManuscriptPricedCuts Require Cut.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Definition hit PW PH degree annotation (a:env) :=
 DegreeProgram.link PW PH degree(TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))
 (a 11)(a 12)(a 13)(a 14)(Succ Zero).
Record paid G (a:env) B : Type := Paid {
 subject : le G(a 13)B; marks : le G(a 14)B; family : le G(a 15)B }.

Theorem from_link G W R V H L K CW CR PW PH degree annotation a d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(hit PW PH degree annotation a))
 (heights:Ledger.inputs G a d h)
 (go:forall J f,TypingViews.moves G J f->forall Y U P,
  let b:=Rows.assign(act f a)Y in
  derives J(model U P(Succ U))->derives J(Computation.old_cuts U P b)->
  paid J b(Ledger.payload(rn f d)(rn f h))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(actual:=PhysicalCuts.from_link G PW PH CW CR CW CR degree _ _ _ _ _ _ (a 3)(a 6)annotation(a 7)
  raw raw(reflexive _ _)pass link(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply(Endpoint.from_pairs G V H W R L K(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(a 9)
  (a 10)(a 11)(a 12)Z(Models.raw source)(Models.six source)(Models.labels source)body operand).
 intros J f mv P s m Y orig rows.
 pose proof(mv _ actual)as actual';rewrite PhysicalCuts.both_ren in actual'.
 pose proof(mv _ raw)as rw;rewrite model_rename in rw.
 pose(cmp:=ArithmeticSubstitutionCrossModel.unique J (rn f(Endpoint.width V W L)) P (rn f CW)(rn f CR) Zero).
 pose(left:=and_left _ _ _ rows);pose(rest:=and_right _ _ _ rows).
 pose(mk:=and_left _ _ _ rest);pose(typecut:=and_right _ _ _ rest).
 pose(cs:=Formation.retarget _ _ _ _ _ _ _ left(cmp _ _ _ _ orig rw left(and_left _ _ _ actual'))).
 pose(cm:=Formation.retarget _ _ _ _ _ _ _ mk(cmp _ _ _ _ orig rw mk(and_right _ _ _ actual'))).
 apply(go J f mv Y _ P orig(and_intro _ _ _ cs(and_intro _ _ _ cm typecut))).
 destruct heights as [arg af am key bf bm bt];constructor.
 - exact(Cut.accepted _ _ _ _ _ _ _ _ _ orig cs(mv _ af)(mv _ bf)).
 - exact(Cut.accepted _ _ _ _ _ _ _ _ _ orig cm(mv _ am)(mv _ bm)).
 - exact(Cut.accepted _ _ _ _ _ _ _ _ _ orig typecut(mv _ af)(mv _ bt)).
Qed.
Print Assumptions from_link.
