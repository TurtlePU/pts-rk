(** Source continuation for the two-board transform. The measured body [k,l]
    in the selected original rows is also the body installed in [Public.inputs]. *)
From Stdlib Require Import List Lia.
From ManuscriptChangedBinders Require Change Funding Images Typed Witness.
From ManuscriptChangedDomain Require Guards.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptMeasuredBinder Require Select.
From ManuscriptFundedBoard Require Three.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticShiftConstructors
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation B := Funding.source.
Local Abbreviation px := Workspace.price.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation fee := ManuscriptMeasuredRebase.Endpoint.fee.

Definition use G z R v p q cap x t Z :=
 forall J f, mv G J f -> forall S H c h cd hd k l A1 C1 y u dd,
 let a := Typed.regs (act f v) c h cd hd A1 C1 dd in
 derives J (Change.witnesses (rn f z) (rn f R) H (act f v) (rn f p) (rn f q)
               (rn f x) (rn f t) c h cd hd k l) ->
 Public.inputs J (B (rn f z)) S (B (rn f z)) H a (rn f p) k l (rn f x) (rn f t) y u ->
 le J l (rn f q) -> le J (Insertion.ceiling a l) (rn f cap) ->
 le J (Converted.height a (rn f p)) (rn f cap) -> le J (fee a (rn f p) l) (rn f cap) ->
 derives J (rename_formula f Z).

Local Lemma install G z R H S v p q cap x t c h cd hd k l A1 C1 y u dd
 (D : Change.input G z R v p q cap x t)
 (md : derives G (Depth.model (B z) H))
 (dst : derives G (model (px (B z)) S (Succ (px (B z)))))
 (ws : derives G (Change.witnesses z R H v p q x t c h cd hd k l))
 (shifts : derives G (Images.acts (B z) R (v 2) (v 4) (v 5) x t A1 C1 y u dd)) :
 Public.inputs G (B z) S (B z) H (Typed.regs v c h cd hd A1 C1 dd) p k l x t y u.
Proof.
 destruct D as [raw guards domain pay clock fields subject classifier sx st].
 pose (num := Guards.alpha _ _ _ _ guards).
 pose (small := Change.visible_fit _ _ _ fields).
 pose (room := ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G z).
 eapply Typed.install; [exact raw |exact md |exact dst |exact guards |exact domain |
                          exact subject |exact classifier | | |exact ws |exact shifts].
 - eapply (ArithmeticScopeConstructors.leaf G false _ _ _ _ _ raw num (eq_reflexivity _ _)).
   exact (transitive _ _ _ _ (Workspace.pay G (invoke Scope [Var 2; unary TSort (Var 10)])
             (Change.visible v) z ltac:(vm_compute; lia) small) room).
 - eapply (ArithmeticShiftConstructors.copy G false _ _ _ _ _ raw num (eq_reflexivity _ _)).
   exact (transitive _ _ _ _ (Workspace.pay G (invoke Shift [Zero; unary TSort (Var 10); unary TSort (Var 10)])
             (Change.visible v) z ltac:(vm_compute; lia) small) room).
Qed.

Local Lemma images G z R v p q cap x t Z (D : Change.input G z R v p q cap x t)
 (go : forall J f, mv G J f -> forall A1 C1 y u dd,
   derives J (Images.acts (rn f (B z)) (rn f R) (rn f (v 2)) (rn f (v 4)) (rn f (v 5))
                            (rn f x) (rn f t) A1 C1 y u dd) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 destruct D as [raw guards domain pay clock fields subject classifier sx st].
 pose (small := Change.visible_fit _ _ _ fields).
 pose (grow := ArithmeticTermTowerBounds.increasing 256 G z).
 assert (room : le G (px (px z)) (B z)).
 { unfold px; rewrite <-ArithmeticTermTowerBounds.iterate_add; apply reflexive. }
 pose (n := transitive _ _ _ _ (fields 2 ltac:(lia)) grow).
 pose (sn := Workspace.pay G (Succ (Var 2)) (Change.visible v) z ltac:(vm_compute; lia) small).
 pose (one := ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G (v 2))).
 eapply (Images.open_all _ _ _ _ _ _ _ _ _ _ raw room sn); [apply and_intro |apply and_intro |exact go].
 - exact (Images.select _ _ _ _ _ _ _ raw room n (transitive _ _ _ _ (fields 4 ltac:(lia)) grow)
           (zero _ _) (Guards.dom _ _ _ _ guards)).
 - exact (Images.select _ _ _ _ _ _ _ raw room n (transitive _ _ _ _ (fields 5 ltac:(lia)) grow)
           (zero _ _) (Guards.dom' _ _ _ _ guards)).
 - exact (Images.select _ _ _ _ _ _ _ raw room sn sx one subject).
 - exact (Images.select _ _ _ _ _ _ _ raw room sn st one classifier).
Qed.

Theorem from_saved G z R v p q cap x t Z
 (D : Change.input G z R v p q cap x t)
 (left : derives G (Side.saved z (Typed.declaration v false) p))
 (right : derives G (Side.saved z (Typed.declaration v true) p))
 (body : derives G (Side.saved z (Typed.inner v false x t) q))
 (go : use G z R v p q cap x t Z) : derives G Z.
Proof.
 eapply (images _ _ _ _ _ _ _ _ _ _ D); intros J f mf A1 C1 y u dd shifts.
 eapply (Three.open_tables J (rn f (px (B z))) (rn f (B z)) Zero).
 intros I g mg S H off tables.
 pose (fg := fun i => g (f i)).
 pose (mfg := Select.join _ _ _ _ _ mf mg).
 pose (dst := and_left _ _ _ tables).
 pose (md := and_left _ _ _ (and_right _ _ _ tables)).
 rewrite ArithmeticEquality.rename_term_comp in dst, md.
 pose proof (mfg _ (Change.raw _ _ _ _ _ _ _ _ _ D)) as src; rewrite model_rename in src.
 pose proof (mfg _ left) as first; pose proof (mfg _ right) as second; pose proof (mfg _ body) as third.
 rewrite Side.moved in first, second, third.
 eapply (Witness.select I (rn fg z) (rn fg (B z)) (rn fg R) H _ _ _ _ _ _ src md
    (mfg _ (ArithmeticTermTowerBounds.increasing 512 G z)) first second third).
 intros K b mb c h cd hd k l saved.
 pose (all_moves := Select.join _ _ _ _ _ mfg mb).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mb _ (mg _ shifts)) as physical.
 rewrite !Images.acts_ren, !ArithmeticEquality.rename_term_comp, Funding.source_ren in physical.
 rewrite !ArithmeticEquality.rename_term_comp, Funding.source_ren, !Change.decl_ren, Change.inner_ren in saved.
 pose proof (mb _ md) as depth.
 rewrite Depth.model_ren, ArithmeticEquality.rename_term_comp, Funding.source_ren in depth.
 pose proof (mb _ dst) as new.
 rewrite model_rename in new.
 change (derives K (model (rn b (rn fg (px (B z)))) (rn b S)
                 (Succ (rn b (rn fg (px (B z))))))) in new.
 rewrite ArithmeticEquality.rename_term_comp in new.
 unfold px in new; rewrite ArithmeticTermTowerBounds.iterate_rename, Funding.source_ren in new.
 pose (source := Change.move _ _ _ _ _ _ _ _ _ _ _ all_moves D).
 pose (inputs := install _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source depth new saved physical).
 pose (hd_paid := and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ saved)))).
 pose (l_paid := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ saved)))).
 destruct (Change.price _ _ _ _ _ _ (Change.pay _ _ _ _ _ _ _ _ _ source) hd_paid l_paid)
   as [[ins var] cut].
 exact (go K _ all_moves (rn b S) (rn b H) c h cd hd k l
   (rn (fun i => b (g i)) A1) (rn (fun i => b (g i)) C1) (rn (fun i => b (g i)) y) (rn (fun i => b (g i)) u) (rn (fun i => b (g i)) dd)
   saved inputs l_paid ins var cut).
Qed.

Print Assumptions from_saved.
