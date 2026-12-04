(** Install a fresh cost head after rebuilding its children. Closure of
    the literal rule bounds its token and proof numbers before insertion. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptObserverWindow Require CostWindow AcceptedWindow.
From ObserverExpansion Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma limits G b q d p k n (F:derives G(funded b q d p k))(B:derives G(Le k n)):
 Rows.fits G(output_field n)[q;d;p;k].
Proof.
 pose proof(and_right _ _ _ F) as J. pose proof(transitive _ _ _ _(and_left _ _ _ J)B) as pk.
 cbn[Rows.fits];repeat split.
 - eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _(and_left _ _ _ F)))|apply common_limit,pk].
 - eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _ J))|apply common_limit,B].
 - eapply transitive;[exact pk|apply price_in_limit].
 - eapply transitive;[exact B|apply price_in_limit].
Qed.
Lemma write G Y K n b q d p k op r (md:derives G(CostProgram.model Y K))(space:derives G(Le(CostWindow.width n)Y))
 (rule:output op r=wt b q d p k)(kids:facts G Y K(children op r))(B:derives G(Le k n)):derives G(ask K Y(wt b q d p k)).
Proof.
 pose proof(Construct.valid _ _ _ _ _ md kids) as F;rewrite rule in F.
 assert(H:derives G(funded b q d p k)) by (destruct b;exact F).
 pose proof(limits _ _ _ _ _ _ _ H B) as paid.
 rewrite <-rule;apply Construct.write;[exact md|exact kids|rewrite rule].
 apply CostWindow.pay with(k:=n);[exact space|cbn;lia|].
 intros x L. destruct(Construct.term_eq_dec x q) as [->|N];[exact(Rows.field_at _ _ _ 0 paid)|].
 destruct(Construct.term_eq_dec x d) as [->|D];[exact(Rows.field_at _ _ _ 1 paid)|].
 destruct(Construct.term_eq_dec x p) as [->|P];[exact(Rows.field_at _ _ _ 2 paid)|].
 assert(x=k) by (cbn in L;intuition congruence);subst;exact(Rows.field_at _ _ _ 3 paid).
Qed.
Definition raw_room G X z n:=Rows.room G X(AcceptedWindow.fields z n).
Lemma syntax G z n x (B:derives G(Le x z)):derives G(Le x(AcceptedWindow.fields z n)).
Proof. eapply transitive;[exact B|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma code G z n x (B:derives G(Le x(output_field n))):derives G(Le x(AcceptedWindow.fields z n)).
Proof. eapply transitive;[exact B|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma fields G U K b q d p k n (md:derives G(CostProgram.model U K))(P:derives G(ask K U(wt b q d p k)))
 (B:derives G(Le k n)):Rows.fits G(output_field n)[q;d;p;k].
Proof. eapply limits;[exact(weight_bounds _ _ _ _ _ _ _ _ md P)|exact B]. Qed.
Lemma parts G U K q x n (md:derives G(CostProgram.model U K))(P:derives G(ask K U(fm false q x)))
 (B:derives G(Le x n)):derives G(Le q(output_field n)).
Proof. eapply transitive;[apply ceiling;exact(and_right _ _ _(and_right _ _ _(mass_bounds _ _ _ _ _ _ md P)))|apply common_limit,B]. Qed.
Print Assumptions write.
