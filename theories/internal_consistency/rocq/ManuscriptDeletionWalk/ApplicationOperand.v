(** Price the active raw operand by its original size and its actual
    deletion cutoff. A retained binder performs precisely one raw Shift. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftPolynomial ArithmeticTermTowerBounds ArithmeticPairSquaring
 ArithmeticCallBounds ArithmeticAdditionCancellation.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptOperandWeakening Require CertificatePrice.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData ApplicationPremises.
From ManuscriptDeletionWalk Require Application ApplicationWindow ApplicationRule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition account v k u:=Le u(CertificatePrice.allowance(it 1004 v)k).
Theorem start G v u (size:derives G(Le u(it 1004 v))):derives G(account v Zero u).
Proof. exact(transitive _ _ _ _ size(CertificatePrice.initial G(it 1004 v))). Qed.
Theorem enter G v k W R u u' (raw:derives G(model W R(Succ W)))(prior:derives G(account v k u))
 (edge:derives G(fact R(Succ W)Shift[Zero;u;u'])):derives G(account v(Succ k)u').
Proof. exact(CertificatePrice.crossing G(it 1004 v)k u u' prior(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw edge)). Qed.
Theorem charged G v k u (index:derives G(Le k(it 1004 v)))(entry:derives G(account v k u)):
 derives G(Le u(it 1008 v)).
Proof.
 pose(B:=it 1004 v). pose(mx:=CertificatePrice.ceiling G B k B(reflexive _ _)index).
 eapply transitive;[exact entry|];eapply transitive;[exact mx|].
 change(derives G(Le(it 2(Add B B))(it(2+(2+1004))v)));rewrite !ArithmeticTermTowerBounds.iterate_add.
 exact(ArithmeticTermTowerBounds.monotone 2 _ _ _(ArithmeticTermTowerBounds.sum_bound G B B B(reflexive _ _)(reflexive _ _))).
Qed.
(** Use the same single-operand size premise used by the conversion
    window at an old bank bounded by v. *)
Theorem from_domain G v V u (bank:derives G(Le V v))(bounded:derives G(Le u(CertificatePrice.allowance v(Succ V)))):
 derives G(Le u(it 1008 v)).
Proof.
 pose(s:=fun i=>match i with 0=>v|_=>V end).
 pose proof(ArithmeticTermTowerBounds.expression_bound (Exp(Exp(Add(Var 0)(Succ(Var 1)))))G s v
 ltac:(intros [|i];first[apply reflexive|exact bank]))as small.
 eapply transitive;[exact bounded|];eapply transitive;[exact small|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition source(p:env):=And(ApplicationWindow.banks p(p 30))(Le(p 0)(it 1004(p 30))).
Lemma source_sub p:subst_formula p(source Var)=source p.
Proof. unfold source,ApplicationWindow.banks,ManuscriptRoundPropagation.Room.raw,ManuscriptRoundPropagation.Room.six,
 ManuscriptRoundPropagation.Room.marks;cbn[subst_formula subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition live S:=forall G p a w,derives G(subst_formula p S)->derives G(source p)->derives G(fixed p)->
 derives G(Application.parent p a w)->derives G(account(p 30)(w 2)(w 5)).
Theorem deduct S (active:live S):branch(And(fixed Var)(And(source Var)S))TypingProgram.elim_app.
Proof.
 apply ApplicationRule.deduct;intros G p a w env E P head op arg.
 change(derives G(And(subst_formula p(source Var))(subst_formula p S)))in env.
 pose proof(and_left _ _ _ env)as F;rewrite source_sub in F.
 pose(small:=and_right _ _ _ F);pose(cap:=transitive _ _ _ _ small(ArithmeticTermTowerBounds.height_monotone 1004 1008 ltac:(lia) G(p 30))).
 pose(d:=and_left _ _ _(and_right _ _ _(and_left _ _ _ P)));pose(kn:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ P)))).
 pose(n:=ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ d(Workspace.field _ _ _ _ _ 0 op))).
 pose(k:=transitive _ _ _ _ kn(transitive _ _ _ _ n small)).
 eapply(ApplicationWindow.sufficient _ _ _ _ _ (and_left _ _ _ F)).
 exact(ApplicationWindow.earlier_inputs G p a w(p 30)op arg cap(charged _ _ _ _ k(active _ _ _ _(and_right _ _ _ env)F E P))).
Qed.
Print Assumptions enter.
Print Assumptions from_domain.
Print Assumptions deduct.

From ManuscriptFixedPass Require Resources.
From ManuscriptPassRounds Require RoundBudget.
From ManuscriptArithmeticPass Require DegreeProgram TowerFunding.
(** Take the processed argument and its marks from the actual physical
    pass row. A hit supplies this row as HitTyping.operand_pass. *)
Theorem from_pass G v w P H d s h u marks count
 (covered:derives G(Le w v))(store:derives G(Eq P(Resources.store w)))
 (row:derives G(DegreeProgram.pass P H d s h u marks count)):
 derives G(And(account v Zero u)(account v Zero marks)).
Proof.
 pose(bound:=RoundBudget.history G w v covered).
 assert(height:RoundBudget.history_levels<=1004).
 { unfold RoundBudget.history_levels,RoundBudget.service_levels,TowerFunding.stride;pose proof RoundBudget.receiver_fits;lia. }
 pose(max:=transitive _ _ _ _(right_equality _ _ _ _ store(reflexive G P))
   (transitive _ _ _ _ bound(ArithmeticTermTowerBounds.height_monotone _ _ height G v))).
 exact(and_intro _ _ _ (start _ _ _(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 row)max))
 (start _ _ _(transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 row)max))).
Qed.
Print Assumptions from_pass.
