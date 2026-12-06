(** Static data of the incoming declaration and chosen proof.  The caller
    names the two raw Shift outputs; the cut-prefix witnesses are internal. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticShiftEnvelopes
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptFundedBeta Require Numeral.
From ManuscriptCutOffset Require Price.
From ManuscriptFormationHeight Require Depth.
From ManuscriptStandaloneWeak Require Site Allocate Receipt.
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
Definition complete(a:env) AC dd:env:=fun i=>match i with 15=>AC|16=>dd|_=>a i end.
Record proof G W R V H (a:env):Type:=ProofData {
 number:derives G(row W R Natural[a 0;a 2]);context:derives G(row W R Context[a 2;a 1]);
 annotation:derives G(row W R Scope[a 2;a 4]);rank:derives G(row W R Natural[a 5;a 6]);
 successor:derives G(row W R Natural[a 3;Succ(a 2)]);
 declaration:derives G(row W R Tree[a 7;Site.decl a]);declaration_height:derives G(Depth.tree V H(a 7)(a 8));
 chosen:derives G(row W R Tree[a 11;Site.orig a]);chosen_height:derives G(Depth.tree V H(a 11)(a 12));
 subject:derives G(row W R Scope[a 2;a 9]);classifier:derives G(row W R Scope[a 2;a 10]);
 left:derives G(row W R Shift[Zero;a 9;a 13]);right:derives G(row W R Shift[Zero;a 10;a 14])
}.
Arguments number {_ _ _ _ _ _} _.
Arguments context {_ _ _ _ _ _} _.
Arguments annotation {_ _ _ _ _ _} _.
Arguments rank {_ _ _ _ _ _} _.
Arguments successor {_ _ _ _ _ _} _.
Arguments declaration {_ _ _ _ _ _} _.
Arguments declaration_height {_ _ _ _ _ _} _.
Arguments chosen {_ _ _ _ _ _} _.
Arguments chosen_height {_ _ _ _ _ _} _.
Arguments subject {_ _ _ _ _ _} _.
Arguments classifier {_ _ _ _ _ _} _.
Arguments left {_ _ _ _ _ _} _.
Arguments right {_ _ _ _ _ _} _.
Lemma move G J f W R V H a(m:mv G J f)(D:proof G W R V H a):proof J(rn f W)(rn f R)(rn f V)(rn f H)(act f a).
Proof. destruct D;constructor;unfold Site.orig,Site.decl,Depth.tree,Depth.row in *;
 repeat match goal with d:derives G ?F |- _=>let r:=fresh in pose proof(m _ d)as r;clear d;
   rewrite fact_rename in r;cbn [map rename_term]in r end;assumption.
Qed.
Definition finish W V a:=Allocate.result(Allocate.width(phase W)V)a.
Lemma moved W V a f:rename_formula f(finish W V a)=finish(rn f W)(rn f V)(act f a).
Proof. unfold finish;rewrite Allocate.moved;reflexivity. Qed.

Theorem install G W R S V H a dd AC (P:=phase W)(D:proof G W R V H a)(old:derives G(model W R(Succ W)))
 (raw:derives G(model P S(Succ P)))(dim:derives G(Depth.model V H))
 (cap:derives G(Le(ArithmeticShiftEnvelopes.limit W)P))
 (ddrow:derives G(row P S Natural[dd;Succ(Succ(a 2))]))(shift:derives G(row P S Shift[Zero;a 4;AC])):
 derives G(finish W V a).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W P R S op xs
   (ArithmeticTermTowerBounds.increasing 256 G W)old raw).
 apply(Allocate.from_rows G P S V H(complete a AC dd)raw dim).
 constructor;first[exact(declaration_height D)|exact(chosen_height D)|exact ddrow|exact shift|
   exact(copy _ _ (number D))|exact(copy _ _ (context D))|exact(copy _ _ (annotation D))|exact(copy _ _ (rank D))|
   exact(copy _ _ (successor D))|exact(copy _ _ (declaration D))|exact(copy _ _ (chosen D))|
   exact(copy _ _ (subject D))|exact(copy _ _ (classifier D))|exact(copy _ _ (left D))|exact(copy _ _ (right D))|
   exact(ArithmeticShiftOutputScope.output_scope G W R P S(a 2)Zero(a 4)AC old raw cap(zero _ _)(annotation D)shift)].
Qed.
Lemma raised G W R S V H a dd (P:=phase W)(D:proof G W R V H a)(old:derives G(model W R(Succ W)))
 (raw:derives G(model P S(Succ P)))(dim:derives G(Depth.model V H))
 (ddrow:derives G(row P S Natural[dd;Succ(Succ(a 2))])):
 derives G(finish W V a).
Proof.
 assert(cap:derives G(Le(ArithmeticShiftEnvelopes.limit W)P)).
 { eapply transitive;[apply Price.shifted|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total G W R P S(a 2)Zero(a 4)old raw cap(zero _ _)(annotation D))|].
 unfold shift_formula;rewrite moved.
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(sh:=and_right _ _ _(and_right _ _ _(here J A)))end.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose proof(m _ ddrow)as n;rewrite fact_rename in n.
 pose proof(m _ cap)as c;cbn [rename_formula]in c;rewrite ArithmeticShiftEnvelopes.limit_rename in c.
 exact(install _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ m D)src dst dim' c n sh).
Qed.

Theorem from_shifts G W R V H a (old:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))(D:proof G W R V H a):
 derives G(finish W V a).
Proof.
 eapply(OriginalPackets.at_model G(phase W));intros J f S m bound raw;rewrite moved.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
 pose(E:=move _ _ _ _ _ _ _ _ m D).
 pose(nfit:=Workspace.field _ _ _ _ _ 1(successor E)).
 eapply(Numeral.successor J(rn f W)(phase(rn f W))(phase(rn f W))S(Succ(rn f(a 2)))_
   (transitive _ _ _ _ nfit(ArithmeticAdditionCancellation.extend_right _ _ _))
   (ArithmeticTermTowerBounds.height_monotone 128 256 ltac:(lia) _ _)(reflexive _ _)raw).
 intros K l ml dd _ n;rewrite moved.
 pose proof(ml _ src)as s;rewrite model_rename in s.
 pose proof(ml _ raw)as r;rewrite model_rename in r.
 pose proof(ml _ dim')as h;rewrite Depth.model_ren in h.
 exact(raised K _ _ _ _ _ _ dd(move _ _ _ _ _ _ _ _ ml E)s r h n).
Qed.
Print Assumptions from_shifts.
