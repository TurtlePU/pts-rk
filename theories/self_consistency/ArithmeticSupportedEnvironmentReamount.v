(** Restrict destination prefix support to a smaller future range. All
    carriers, offset maps, witnesses and worker facts remain the same. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginSyntax ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry ArithmeticPrefixTypingSupport
 ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticSupportedEnvironmentReamount.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in getH T].
Lemma at_up P a I k:up_parameters k (reamount P a I)=reamount (up_parameters k P) (up k a) (up k I).
Proof. destruct P;reflexivity. Qed.
Definition query G P J n D t A a I d E u V
 (HA:derives G (Le a (amount P))) (ST:derives G (scope P n t)) (SA:derives G (scope P n A))
 (H:derives G (future P J n D t A))
 (X:derives G (ArithmeticFusedFutureTyping.possible (reamount P a I) n D t A d E u V)):
 derives G (typed J (Add n d) E u V).
Proof.
 eapply (ArithmeticFusedFutureTyping.use _ P J n D t A d E u V).
 - do 4 (apply and_intro;[first [exact ST|exact SA|getH X]|]);exact H.
 - eapply (transitive G d a (amount P));[getH X|exact HA].
 - getH X.
 - getH X.
Defined.
Definition futures G P J n D t A a I
 (HA:derives G (Le a (amount P))) (ST:derives G (scope P n t)) (SA:derives G (scope P n A))
 (H:derives G (future P J n D t A)):derives G (future (reamount P a I) J n D t A).
Proof.
 pose (b:=ArithmeticFusedFutureTyping.box (reamount P a I)).
 pose proof (push 4 b G _ HA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
 pose proof (push 4 b G _ ST) as PT;unfold raise in PT;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in PT.
 pose proof (push 4 b G _ SA) as PS;unfold raise in PS;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in PS.
 pose proof (push 4 b G _ H) as PH;unfold raise in PH;rewrite ArithmeticFusedFutureTyping.all_ren in PH.
 unfold future,ArithmeticFusedFutureTyping.all_prefixes;rewrite at_up.
 apply introduce,imp_intro;eapply (query _ (up_parameters 4 P) (ArithmeticHereditaryNormalSetup.up_parameters 4 J)
   (up 4 n) (up 4 D) (up 4 t) (up 4 A) (up 4 a) (up 4 I));
 [apply under;exact PA|apply under;exact PT|apply under;exact PS|apply under;exact PH|apply here].
Defined.
Definition point G P n D d u V t A a I (HA:derives G (Le a (amount P)))
 (H:derives G (ArithmeticFusedFutureEntry.point P n D d u V t A)):
 derives G (ArithmeticFusedFutureEntry.point (reamount P a I) n D d u V t A).
Proof. do 4 (apply and_intro;[getH H|]);eapply futures;[exact HA|getH H|getH H|getH H]. Defined.
Definition entry G P n D d u V a I (HA:derives G (Le a (amount P)))
 (H:derives G (ArithmeticFusedFutureEntry.entry P n D d u V)):
 derives G (ArithmeticFusedFutureEntry.entry (reamount P a I) n D d u V).
Proof.
 pose proof (push 2 (src_bound P) G _ HA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
 unfold ArithmeticFusedFutureEntry.entry in *;rewrite at_up.
 eapply ArithmeticBoundedBlockMapping.map_block;[eapply point;[relax PA|apply here]|exact H].
Defined.
Definition support G Q L n D d l F u V a I (HA:derives G (Le a (amount Q)))
 (H:derives G (ArithmeticPrefixTypingSupport.support Q L n D d l F u V)):
 derives G (ArithmeticPrefixTypingSupport.support (reamount Q a I) L n D d l F u V).
Proof.
 unfold ArithmeticPrefixTypingSupport.support in *;eapply or_elim;[exact H|apply or_left,here|].
 apply or_right;eapply or_elim;[apply here|apply or_left,here|apply or_right;eapply entry;[relax HA|apply here]].
Defined.
Definition value G P Q N L r m C n D d l F Z i A u V a I (HA:derives G (Le a (amount Q)))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.value P Q N L r m C n D d l F Z i A u V)):
 derives G (ArithmeticSupportedEnvironmentSyntax.value P (reamount Q a I) N L r m C n D d l F Z i A u V).
Proof.
 apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 apply and_intro;[eapply support;[exact HA|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))]|
 exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))].
Defined.
Definition witness G P Q N L r m C n D d l F Z i A a I (HA:derives G (Le a (amount Q)))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.witness P Q N L r m C n D d l F Z i A)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness P (reamount Q a I) N L r m C n D d l F Z i A).
Proof.
 pose proof (push 2 L G _ HA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
 unfold ArithmeticSupportedEnvironmentSyntax.witness in *;rewrite at_up.
 eapply ArithmeticBoundedBlockMapping.map_block;[eapply value;[relax PA|apply here]|exact H].
Defined.
Definition entries G O P Q N L r m C n D d k E l F Z a I (HA:derives G (Le a (amount Q)))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.entries O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries O P (reamount Q a I) N L r m C n D d k E l F Z).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound O) G _ HA) as PA;unfold raise in PA;cbn [rename_formula] in PA.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite ArithmeticSupportedEnvironmentSyntax.entries_rename in PH.
 unfold ArithmeticSupportedEnvironmentSyntax.entries;rewrite at_up.
 apply introduce,imp_intro,imp_intro;eapply witness;[relax PA|].
 eapply ArithmeticSupportedEnvironmentSyntax.use_entries;[relax PH|apply under,here|apply here].
Defined.
Definition environment G O P Q N L r m C n D d k E l F Z a I (HA:derives G (Le a (amount Q)))
 (H:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q N L r m C n D d k E l F Z)):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment O P (reamount Q a I) N L r m C n D d k E l F Z).
Proof. apply and_intro;[exact (and_left _ _ _ H)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ H))|]].
 eapply entries;[exact HA|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
End ArithmeticSupportedEnvironmentReamount.
Print Assumptions ArithmeticSupportedEnvironmentReamount.futures.
Print Assumptions ArithmeticSupportedEnvironmentReamount.environment.
