(** The literal copy of two guarded operands inherits their common
    hereditary numerical ceiling. The capacity of the new ceiling graph
    is determined before that graph or the result stamp is selected. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticRankedSubstitutionSupply ArithmeticRankedLabelCeiling ArithmeticStampCeilingRows ArithmeticStampCeilingOffsetSyntax ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticStampCopyLexicalWorkspace ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedSetup ArithmeticStampCopyCeilingSyntax ArithmeticStampCopyCeiling ArithmeticGuardedContractumAmbient ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticGuardedContractumCeiling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation cp:=ArithmeticGuardedContractumAmbient.copy.
Definition limits (s:fs) B A U D T:=And (ceil A U) (And (act U A B (s 30) (s 31)) (And (ceil D T) (act T D B (s 17) (s 11)))).
Lemma limits_ren s B A U D T f:rename_formula f (limits s B A U D T)=limits (ren f s) (rn f B) (rn f A) (rn f U) (rn f D) (rn f T).
Proof. unfold limits;cbn [rename_formula];rewrite !ArithmeticRankedLabelCeiling.model_rename,!ArithmeticRankedLabelCeiling.actual_rename;reflexivity. Qed.
Definition cells (p:fs) B A U D T V Z (i:nat):=match i with 36=>B|37=>A|38=>U|39=>D|40=>T|41=>V|42=>Z|_=>p i end.
Definition size (s:fs) N B D:=let w:=common_at s N in
 Add (ArithmeticStampCeilingRows.size (Add B (Add D w)))
     (ArithmeticStampCeilingRows.size (Add B (Add w (ArithmeticStampCopySupply.copy_cap s)))).
Lemma size_ren s N B D f:rn f (size s N B D)=size (ren f s) (rn f N) (rn f B) (rn f D).
Proof. unfold size,ArithmeticStampCeilingRows.size,ArithmeticRankedLabelCeiling.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite common_at_ren,ArithmeticStampCopySupply.cap_rename;reflexivity. Qed.
Local Abbreviation tables:=ArithmeticStampCopyLexicalStorage.tables.
Definition extend G p B A U D T V Z (L:tables G p):tables G (cells p B A U D T V Z).
Proof. destruct L;constructor;assumption. Defined.
Theorem inherit G s o P N S0 C R O E Q H l B A U D T Z
 (F:fam G s P) (SF:derives G (scoped s N S0)) (OG:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s N) R O E))) (S:derives G (pair (common_at s N) R (size_at s N) Q H))
 (CP:derives G (cp s C l)) (L:derives G (limits s B A U D T)) (MCe:derives G (ceil (size s N B D) Z)):
 derives G (act Z (size s N B D) B (s 36) l).
Proof.
 pose (p:=cells_at s o N C R O Q H);pose (q:=cells p B A U D T (size s N B D) Z).
 pose proof (ArithmeticStampCopyGuardedSetup.setup_in G s o P N S0 C R O E Q H F SF OG MC CO S) as store.
 pose proof (ArithmeticStampCopyGuardedSetup.initial G s o P N S0 C R O E Q H l F SF CO CP) as start.
 pose proof (and_left _ _ _ L) as bm;pose proof (and_right _ _ _ L) as bl;pose proof (and_left _ _ _ bl) as bo;pose proof (and_right _ _ _ bl) as al.
 eapply (ArithmeticStampCopyCeiling.preserve G q (s 28) (s 29) (s 30) (s 31) (s 32) (s 33) (s 34) Zero (s 17) (s 36) l).
 - apply extend;exact store.
 - constructor;[exact bm|eapply and_left;exact al|exact MCe|eapply and_right;exact al|apply reflexive].
 - exact (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ F).
 - exact start.
 - exact bo.
Qed.
End ArithmeticGuardedContractumCeiling.
Print Assumptions ArithmeticGuardedContractumCeiling.inherit.
