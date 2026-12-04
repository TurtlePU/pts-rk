(** Allocate the shifted declaration and successor numeral before passing the actual rows to the tagged replay. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticShiftEnvelopes
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptFundedBeta Require Numeral.
From ManuscriptCutOffset Require Price.
From ManuscriptFormationHeight Require Depth.
From ManuscriptStandaloneWeak Require Import Prepare.
From ManuscriptShiftPrepare Require Donor.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation phase:=Workspace.price.
Definition base W V:=Add(phase W)V.
Definition use G W V H a Z:=Donor.use G(base W V)V H a Z.
Lemma next G J f W V H a Z(m:mv G J f)(go:use G W V H a Z):
 use J(rn f W)(rn f V)(rn f H)(act f a)(rename_formula f Z).
Proof.
 pose proof(Donor.next _ _ _ _ _ _ _ _ m go)as out.
 change (Donor.use J(rn f(base W V))(rn f V)(rn f H)(act f a)(rename_formula f Z)) in out.
 unfold base in out;cbn [rename_term]in out;rewrite Donor.price_ren in out;exact out.
Qed.
Theorem install G W R S V H a dd AC Z (P:=phase W)(D:proof G W R V H a)(old:derives G(model W R(Succ W)))
 (raw:derives G(model P S(Succ P)))(dim:derives G(Depth.model V H))
 (cap:derives G(Le(ArithmeticShiftEnvelopes.limit W)P))
 (ddrow:derives G(row P S Natural[dd;Succ(Succ(a 2))]))(shift:derives G(row P S Shift[Zero;a 4;AC]))
 (go:use G W V H a Z): derives G Z.
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W P R S op xs
   (ArithmeticTermTowerBounds.increasing 256 G W)old raw).
 eapply(Donor.widen G P S V H a AC dd Z raw dim);[|exact go].
 constructor;first[exact(declaration_height D)|exact(chosen_height D)|exact ddrow|exact shift|
   exact(copy _ _ (number D))|exact(copy _ _ (context D))|exact(copy _ _ (annotation D))|exact(copy _ _ (rank D))|
   exact(copy _ _ (successor D))|exact(copy _ _ (declaration D))|exact(copy _ _ (chosen D))|
   exact(copy _ _ (subject D))|exact(copy _ _ (classifier D))|exact(copy _ _ (left D))|exact(copy _ _ (right D))|
   exact(ArithmeticShiftOutputScope.output_scope G W R P S(a 2)Zero(a 4)AC old raw cap(zero _ _)(annotation D)shift)].
Qed.
Lemma raised G W R S V H a dd Z (P:=phase W)(D:proof G W R V H a)(old:derives G(model W R(Succ W)))
 (raw:derives G(model P S(Succ P)))(dim:derives G(Depth.model V H))
 (ddrow:derives G(row P S Natural[dd;Succ(Succ(a 2))]))
 (go:use G W V H a Z): derives G Z.
Proof.
 assert(cap:derives G(Le(ArithmeticShiftEnvelopes.limit W)P)).
 { eapply transitive;[apply Price.shifted|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total G W R P S(a 2)Zero(a 4)old raw cap(zero _ _)(annotation D))|].
 unfold shift_formula.
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(sh:=and_right _ _ _(and_right _ _ _(here J A)))end.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose proof(m _ ddrow)as n;rewrite fact_rename in n.
 pose proof(m _ cap)as c;cbn [rename_formula]in c;rewrite ArithmeticShiftEnvelopes.limit_rename in c.
 exact(install _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ m D)src dst dim' c n sh (next _ _ _ _ _ _ _ _ m go)).
Qed.

Theorem from_shifts G W R V H a Z (old:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))(D:proof G W R V H a)
 (go:use G W V H a Z): derives G Z.
Proof.
 eapply(OriginalPackets.at_model G(phase W));intros J f S m bound raw.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose(E:=move _ _ _ _ _ _ _ _ m D).
 pose(nfit:=Workspace.field _ _ _ _ _ 1(successor E)).
 eapply(Numeral.successor J(rn f W)(phase(rn f W))(phase(rn f W))S(Succ(rn f(a 2)))_
   (transitive _ _ _ _ nfit(ArithmeticAdditionCancellation.extend_right _ _ _))
   (ArithmeticTermTowerBounds.height_monotone 128 256 ltac:(lia) _ _)(reflexive _ _)raw).
 intros K l ml dd _ n.
 pose proof(ml _ src)as s;rewrite model_rename in s.
 pose proof(ml _ raw)as r;rewrite model_rename in r.
 pose proof(ml _ dim')as h;rewrite Depth.model_ren in h.
 exact(raised K _ _ _ _ _ _ dd _(move _ _ _ _ _ _ _ _ ml E)s r h n(next _ _ _ _ _ _ _ _ ml(next _ _ _ _ _ _ _ _ m go))).
Qed.
Print Assumptions from_shifts.
