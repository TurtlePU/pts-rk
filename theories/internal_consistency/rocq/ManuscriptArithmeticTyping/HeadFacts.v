(** The fresh telescope has just grade zero. A neutral application has
    a neutral operator; a lambda cannot be the head of a neutral spine. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
 ArithmeticFactTransport ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticEquality ArithmeticLogicalDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Definition empty := atom GEmpty.
Definition probe_grades := TypingProgram.extend empty Zero.
Definition probe_types := TypingProgram.extend empty (sort (nc 0)).
Definition inert V H t := fact H (Succ V) Positive [t].
Definition lookup V H E i g := fact H (Succ V) Maximum [E;i;g].
Local Ltac cases_in k I := destruct k;cbn in I;try solve [exfalso;intuition discriminate].
Local Ltac rename_fact := unfold inert,lookup;rewrite fact_rename;cbn [map rename_term].
Local Ltac field F j :=
 let E:=fresh "field" in pose proof (F j) as E;
 cbn [head_row fst snd nth grade_at neutral] in E; exact E.
Definition empty_lookup G V R m H i g Z (M:derives G (TypingProgram.model V R m H))
 (L:derives G (lookup V H empty i g)) : derives G Z.
Proof.
 eapply (inspect _ _ _ _ _ grades _ _ _ grade_group grade_family M L).
 intros k I;cases_in k I;intros J f a mv F C S;apply false_elim.
 all:eapply ArithmeticTreeDeductions.unary_small with (i:=ArithmeticTreeCodes.tag_number GEmpty);
   [cbn;lia|field F 0].
Qed.
Definition probe_lookup G V R m H i g (M:derives G (TypingProgram.model V R m H))
 (L:derives G (lookup V H probe_grades i g)) : derives G (Eq g Zero).
Proof.
 eapply (inspect _ _ _ _ _ grades _ _ _ grade_group grade_family M L).
 intros k I;cases_in k I;intros J f a mv F C S;cbn [rename_formula rename_term].
 - eapply transitivity;[apply symmetry;field F 2|].
   pose proof (F 0) as E;cbn [head_row grade_at snd nth] in E.
   unfold probe_grades,TypingProgram.extend in E;rewrite ArithmeticBinaryConstructors.binary_rename in E.
   exact (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ E).
 - pose proof (mv _ M) as K;rewrite model_ren in K.
   eapply (empty_lookup _ _ _ _ _ (a 2) (a 3) _ K).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 2;a 3]).
   + split;[|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
     pose proof (F 0) as E;cbn [head_row grade_at snd nth] in E.
     unfold probe_grades,TypingProgram.extend in E;rewrite ArithmeticBinaryConstructors.binary_rename in E.
     exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ E).
   + exact (C 0 _ _ eq_refl).
Qed.
Definition operator G V R m H s u (M:derives G (TypingProgram.model V R m H))
 (N:derives G (inert V H (ap s u))) : derives G (inert V H s).
Proof.
 eapply (inspect _ _ _ _ _ heads _ _ _ neutral_group neutral_family M N).
 intros k I;cases_in k I;intros J f a mv F C S;rename_fact.
 all:pose proof (F 0) as E;cbn [head_row neutral snd nth] in E;unfold ap in E;rewrite ArithmeticBinaryConstructors.binary_rename in E.
 1-3:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0]);[split;[|exact tt]|exact (C 0 _ _ eq_refl)].
 exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ E).
Qed.
Definition no_lambda G V R m H A b Z (M:derives G (TypingProgram.model V R m H))
 (N:derives G (inert V H (lam A b))) : derives G Z.
Proof.
 eapply (inspect _ _ _ _ _ heads _ _ _ neutral_group neutral_family M N).
 intros k I;cases_in k I;intros J f a mv F C S;apply false_elim.
 all:pose proof (F 0) as E;cbn [head_row neutral snd nth] in E;unfold lam in E;rewrite ArithmeticBinaryConstructors.binary_rename in E.
 all:eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate.
Qed.
Print Assumptions probe_lookup.
Print Assumptions operator.
Print Assumptions no_lambda.
