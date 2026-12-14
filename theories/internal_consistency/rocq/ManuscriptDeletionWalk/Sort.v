(** The physical sort clause preserves its proof key. The same key is
    installed in both receiving tables and posted as an unchanged trace. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticFactTransport.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Double TraceBuild.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptOperandWalk Require Formation.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptDeletionWalk Require Import Invariant Services Rules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation zsort:=SubjectTags.zero_sort.
Local Ltac section_of h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in section_of r].
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Theorem deduct:branch(fixed Var)ax_sort.
Proof.
 intros G p a w env M head locals children original IH fit req;rewrite fixed_sub in env.
 pose(local:=and_left _ _ _ req).
 pose(b:=raw_banks _ p env);pose(m:=model_at b 10 ltac:(simpl;tauto)).
 pose(N:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)
  (transitive _ _ _ _(sz _ _ b)(zw _ _ b))Natural _ (original 0 _ _ eq_refl)).
 pose(x:=coords ax_sort a);pose(c:=node CSort[a 3]).
 assert(full:derives G(cut p w(w 5)(sort(a 3))(w 11)))by(section_of local).
 assert(label:derives G(cut p w(w 6)(w 10)(w 12)))by(section_of local).
 assert(family:derives G(cut p w(w 5)zsort(w 13)))by(section_of local).
 pose(pr:=and_right _ _ _ req).
 assert(lab:derives G(CertificateLabels.row(p 18)(p 19)c(w 10)))by(section_of local).
 pose(tag:=Formation.inert G false _ _ a _ (receiver _ p 2 _ eq_refl env)lab).
 pose(es:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ m full).
 pose(et:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ m family).
 assert(mark0:derives G(cut p w(w 6)zsort(w 12))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [w 2;w 6;w 10;w 12]);[|exact label].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(tag,(eq_reflexivity _ _,tt)))). }
 pose(eh:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ m mark0).
 pose(tr:=fun i=>nth i[p 20;w 9;c]Zero).
 pose(trace:=TraceBuild.write G(p 21)(p 23)(p 24)Rewrite.unchanged tr(w 14)(w 15)
 (receiver _ p 3 _ eq_refl env)(receiver _ p 6 _ eq_refl env)ltac:(section_of pr)
 ltac:(intros i xs impossible;destruct i;discriminate)(eq_reflexivity _ _)ltac:(section_of pr)ltac:(section_of pr)ltac:(section_of pr)).
 pose(code_fit:=transitive _ _ _ _(transitive _ _ _ _(and_right _ _ _ trace)
   ltac:(section_of pr))(receiver _ p 8 _ eq_refl env)).
 pose(raw_fit:=receiver _ p 7 _ eq_refl env).
 pose(idx_fit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 N)raw_fit).
 pose(val_fit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 N)raw_fit).
 pose(subject_fit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 full)raw_fit).
 pose(zero_fit:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 2 family)raw_fit).
 pose(wfit:=fun i (hi:i<16)=>transitive _ _ _ _ (fit i hi)(receiver _ p 9 _ eq_refl env)).
 assert(fr:derives G(frame p x w))by(section_of local).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fr))).
 apply(put G p x w c);apply and_intro;[|exact(and_left _ _ _ trace)].
 eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ es eh et);apply and_intro.
 - pose(r:=fun i=>nth i[w 1;w 3;w 4;a 3;a 4]Zero).
   apply(Install.typing _ _ _ _ _ (p 22)ax_sort r(receiver _ p 0 _ eq_refl env)(receiver _ p 4 _ eq_refl env)).
   + apply Install.at_field;collect;first[exact idx_fit|exact val_fit|apply wfit;lia].
   + change(Install.fit G(p 22)[w 1;w 3;w 4;c;sort(a 3);zsort;Zero]);collect;
     first[exact code_fit|exact subject_fit|exact zero_fit|apply zero|apply wfit;lia].
   + cbn;auto.
   + apply and_intro;[exact wf|apply eq_reflexivity].
   + apply and_intro;[exact N|apply eq_reflexivity].
 - apply(Install.label _ _ _ (p 22)SubjectTags.sort_case(fun i=>nth i[a 3]Zero)
   (receiver _ p 1 _ eq_refl env)(receiver _ p 5 _ eq_refl env)).
   + apply Install.at_field;collect;exact idx_fit.
   + change(Install.fit G(p 22)[c;zsort]);collect;first[exact code_fit|exact zero_fit].
   + apply eq_reflexivity.
Qed.
Print Assumptions deduct.
