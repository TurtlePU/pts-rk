(** Install the dependent application on the two chosen child keys. The
    commuting substitution square recovers the parent's literal classifier
    at the incoming cutoff, including below retained binders. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassCertificateCost Require Pricing.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData.
From ManuscriptDeletionWalk Require Application.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pair:=CertificateLabels.paired.
Definition key(a t:env) cf cu:=CertificateJoin.app_code(a 3)(a 4)(t 6)(t 7)(t 0)(t 1)cf cu.
Definition child side (p a w t:env) q:=
 let x:=ApplicationData.child side a in let v:=ApplicationData.state side a w t in
 pair(p 16)(p 17)(p 14)(p 15)(v 1)(v 3)(v 4)q(v 11)(v 12)(v 13)(x 6).
Definition result(p a w t:env) cf cu:=
 pair(p 16)(p 17)(p 14)(p 15)(w 1)(w 3)(w 4)(key a t cf cu)(w 11)(w 12)(w 13)(a 12).
Lemma written a w t cf cu:key a t cf cu=Pricing.written SubjectTags.application_case(Application.destination a w t cf cu).
Proof. reflexivity. Qed.

Theorem write G p a w t cf cu (fixed:derives G(Services.fixed p))
 (req:derives G(Invariant.request p(Rules.coords elim_app a)w))(site:derives G(ApplicationData.details p a w t))
 (fit:forall i,i<16->le G(w i)(p 25))
 (op:derives G(child true p a w t cf))(arg:derives G(child false p a w t cu))
 (room:le G(key a t cf cu)(p 22)):derives G(result p a w t cf cu).
Proof.
 pose(shape:=and_left _ _ _ site).
 pose(sx:=and_left _ _ _ shape);pose(sh:=and_right _ _ _ shape).
 pose(rank:=and_left _ _ _(and_right _ _ _ site)).
 pose(dom:=and_left _ _ _ rank);pose(cod:=and_left _ _ _(and_right _ _ _ rank)).
 pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ rank))).
 pose(fees:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site))))).
 pose(inc:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fees))))).
 pose(write_width:=receiver _ p 4 _ eq_refl fixed).
 pose(raw_inc:=transitive _ _ _ _(receiver _ p 7 _ eq_refl fixed)
   (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 22))write_width)).
 pose(wfit:=fun i(hi:i<16)=>transitive _ _ _ _(fit i hi)(receiver _ p 9 _ eq_refl fixed)).
 pose(full:=left_equality _ _ _ _ sx(wfit 11 ltac:(lia))).
 pose(marks:=left_equality _ _ _ _ sh(wfit 12 ltac:(lia))).
 pose(grade:=and_left _ _ _(and_left _ _ _ req)).
 pose(cut:=ApplicationData.result_cut _ _ _ _ _ fixed req site).
 unfold result;eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sh(eq_reflexivity _ _)).
 eapply(CertificateJoin.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cf cu _ _ _ _ _ _
 (receiver _ p 0 _ eq_refl fixed)(receiver _ p 1 _ eq_refl fixed)raw_inc inc op arg dom cod mx cut).
 - eapply transitive;[apply(Install.typing_address _ (p 22))|exact write_width].
   repeat apply Conversion.cons_fit;first[exact(Conversion.nil_fit _ _)|exact room|exact full|exact grade|apply wfit;lia].
 - eapply transitive;[apply(Install.label_address _ (p 22))|exact(receiver _ p 5 _ eq_refl fixed)].
   repeat apply Conversion.cons_fit;first[exact(Conversion.nil_fit _ _)|exact room|exact marks].
Qed.
Print Assumptions write.
