(** Prepare the same source-relative receiver as measured lookup while keeping
    the exact extended judgment available to the synchronized induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticEquality
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds.
From SourceInduction Require OriginalPackets.
From ManuscriptStandaloneWeak Require Site Prepare.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation P := Workspace.price.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation rows := ManuscriptStandaloneWeak.Site.rows.

Lemma price_ren B f : rn f(P B)=P(rn f B).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.

Definition use G B V H a Z := forall J f,mv G J f->forall R AC dd,
 let b:=Prepare.complete(act f a)AC dd in
 derives J(raw(P(rn f B))R)->derives J(Depth.model(rn f V)(rn f H))->
 le J(rn f V)(P(rn f B))->(forall i,i<17->le J(b i)(rn f B))->
 rows J(P(rn f B))R(rn f V)(rn f H)b->derives J(rename_formula f Z).

Lemma reindex G W R V H a b (eqs:forall i,a i=b i)(D:rows G W R V H a):rows G W R V H b.
Proof.
 destruct D;constructor;unfold ManuscriptStandaloneWeak.Site.decl,ManuscriptStandaloneWeak.Site.orig in *;repeat rewrite <-eqs;assumption.
Qed.
Lemma compose G J I f g(m:mv G J f)(n:mv J I g):mv G I(fun i=>g(f i)).
Proof. intros A d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply n,m,d. Qed.
Lemma next G J f B V H a Z(m:mv G J f)(go:use G B V H a Z):
 use J(rn f B)(rn f V)(rn f H)(act f a)(rename_formula f Z).
Proof.
 intros I g mg R AC dd b src dim fee fit D;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert(eqv:forall i,b i=Prepare.complete(act(fun i=>g(f i))a) AC dd i).
 { intro i;unfold b,Prepare.complete,act;do 17 (destruct i as [|i];[first[reflexivity|apply ArithmeticEquality.rename_term_comp]|]).
   apply ArithmeticEquality.rename_term_comp. }
 apply(go I _ (compose _ _ _ _ _ m mg)R AC dd).
 - rewrite ArithmeticEquality.rename_term_comp in src;exact src.
 - rewrite !ArithmeticEquality.rename_term_comp in dim;exact dim.
 - rewrite !ArithmeticEquality.rename_term_comp in fee;exact fee.
 - intros i hi;pose proof(fit i hi)as h;rewrite eqv,ArithmeticEquality.rename_term_comp in h;exact h.
 - rewrite !ArithmeticEquality.rename_term_comp in D;exact(reindex _ _ _ _ _ _ _ eqv D).
Qed.

Theorem widen G W R V H a AC dd Z (src:derives G(raw W R))(dim:derives G(Depth.model V H))
 (D:rows G W R V H(Prepare.complete a AC dd))(go:use G(Add W V)V H a Z):derives G Z.
Proof.
 pose(B:=Add W V);pose(s:=ArithmeticTermTowerBounds.increasing 256 G B).
 pose(w:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G W V)s).
 pose(v:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G W V)s).
 eapply(OriginalPackets.at_model G(P B));intros J f R' m room raw';rewrite price_ren in raw'.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht.
 pose proof(m _ w)as width;cbn [rename_formula]in width;rewrite price_ren in width.
 pose proof(m _ v)as height;cbn [rename_formula]in height;rewrite price_ren in height.
 apply(go J f m R'(rn f AC)(rn f dd)raw' ht height).
 - intros i hi;pose proof(m _ (ManuscriptStandaloneWeak.Site.fits _ _ _ _ _ _ D i hi))as fit.
   unfold Prepare.complete,act;do 17 (destruct i as [|i];[exact fit|]);exact fit.
 - eapply reindex;[|exact(ManuscriptStandaloneWeak.Site.widen _ _ _ _ _ _ _ _ old raw' width(ManuscriptStandaloneWeak.Site.move _ _ _ _ _ _ _ _ m D))].
   intro i;unfold act,Prepare.complete;do 17 (destruct i as [|i];[reflexivity|]);reflexivity.
Qed.
Print Assumptions widen.
