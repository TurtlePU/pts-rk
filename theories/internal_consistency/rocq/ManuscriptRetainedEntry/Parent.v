(** Install the abstraction on its selected child key in the same receiving
    six/label banks. The sole extra room charge is for the literal parent key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassDeletedRules Require BinderInstall LambdaTyping.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptDeletionWalk Require Import Invariant Services Abstraction.
From ManuscriptRetainedEntry Require View.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation paired:=CertificateLabels.paired.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=TypingProgram.extend.
Definition key (a t:env) q:=LambdaTyping.cert(a 3)(a 4)(t 0)(t 1)(t 2)q.
Definition child p (a w t:env) q:=paired(p 16)(p 17)(p 14)(p 15)(Succ(w 1))
 (ext(w 3)(t 0))(ext(w 4)(a 9))q(t 1)(t 4)(t 2)(a 10).
Definition result p (a w t:env) q:=paired(p 16)(p 17)(p 14)(p 15)(w 1)(w 3)(w 4)
 (key a t q)(w 11)(w 12)(w 13)(a 11).
Local Ltac collect:=repeat match goal with
 | |-Install.fit _ _ (_::_)=> apply Conversion.cons_fit
 | |-Install.fit _ _ []=> apply Conversion.nil_fit end.
Theorem write G p a w t q (site:View.data G p a w t)(row:derives G(child p a w t q))
 (room:le G(key a t q)(p 22)):derives G(result p a w t q).
Proof.
 destruct site as [[[[[env0 req]rank]source]fits]real].
 destruct real as [shape wire physical shift sq request reached vis].
 pose(sx:=and_left _ _ _ shape);pose(sh:=and_left _ _ _(and_right _ _ _ shape));pose(st:=and_right _ _ _(and_right _ _ _ shape)).
 pose(to_write:=receiver _ p 7 _ eq_refl env0).
 pose(wsize:=fun i (hi:i<16)=>transitive _ _ _ _ (fits i hi)(receiver _ p 9 _ eq_refl env0)).
 pose(xs:=left_equality _ _ _ _ sx (wsize 11 ltac:(lia))).
 pose(ms:=left_equality _ _ _ _ sh (wsize 12 ltac:(lia))).
 pose(ts:=left_equality _ _ _ _ st (wsize 13 ltac:(lia))).
 pose(hs:=transitive _ _ _ _ (vis 12 ltac:(lia)ltac:(lia))(receiver _ p 9 _ eq_refl env0)).
 pose(na:=and_left _ _ _ rank);pose(nb:=and_left _ _ _(and_right _ _ _ rank));pose(mx:=and_right _ _ _(and_right _ _ _ rank)).
 pose(i0:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 na)to_write).
 pose(j0:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 nb)to_write).
 pose(g0:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 mx)to_write).
 pose(fields:=[a 3;a 4;t 0;t 1;t 2;q]).
 pose(slot:=fun j (hi:j<6)=>transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
  (GradeInduction.child_code G CAbstraction fields j hi))room).
 pose(dst:=Abstraction.destination a w t q).
 unfold result;eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sh st);apply and_intro.
 - apply(Install.typing _ _ _ _ _(p 22)intro_lam dst(receiver _ p 0 _ eq_refl env0)(receiver _ p 4 _ eq_refl env0)).
   + apply Install.at_field;collect;first[exact i0|exact j0|exact g0|apply wsize;lia|
     exact(slot 0 ltac:(lia))|exact(slot 1 ltac:(lia))|exact(slot 2 ltac:(lia))|
     exact(slot 3 ltac:(lia))|exact(slot 4 ltac:(lia))|exact(slot 5 ltac:(lia))].
   + change(Install.fit G(p 22)[w 1;w 3;w 4;key a t q;lam(t 0)(t 1);prod(a 3)(a 4)(t 0)(t 2);a 11]);collect;
     first[exact room|exact xs|exact ts|exact g0|apply wsize;lia].
   + cbn;auto 8.
   + exact(and_intro _ _ _ (and_left _ _ _ row)(eq_reflexivity _ _)).
   + exact(and_intro _ _ _ na(and_intro _ _ _ nb(and_intro _ _ _ mx(eq_reflexivity _ _)))).
 - pose(l:=fun i=>nth i[a 3;a 4;t 0;t 1;t 2;q;t 4]Zero).
   apply(Install.label _ _ _(p 22)SubjectTags.lambda_case l(receiver _ p 1 _ eq_refl env0)(receiver _ p 5 _ eq_refl env0)).
   + apply Install.at_field;collect;first[exact hs|exact(slot 0 ltac:(lia))|exact(slot 1 ltac:(lia))|
     exact(slot 2 ltac:(lia))|exact(slot 3 ltac:(lia))|exact(slot 4 ltac:(lia))|exact(slot 5 ltac:(lia))].
   + change(Install.fit G(p 22)[key a t q;lam(SubjectTags.grades(a 3)(a 4))(t 4)]);collect;assumption.
   + exact(and_intro _ _ _ (and_right _ _ _ row)(eq_reflexivity _ _)).
Qed.
Print Assumptions write.
