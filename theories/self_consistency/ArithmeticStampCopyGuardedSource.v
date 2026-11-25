(** Both source guards refer to the same two labels supplied to the actual
    substitution. Their original finite selector and syntax observers can
    be independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopySupply ArithmeticStampCopyLexicalStorage ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyGuardedSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation selected:=ArithmeticSelectedStampProgram.model.
Local Abbreviation guarded:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation gmodel:=ArithmeticGuardedStampProgram.model.
Definition origin V Q W R H n t l:=And (original W R (Succ W)) (And (selected V R (Succ W) Q) (And (gmodel V Q (Succ V) H) (guarded H V n t l))).
Lemma origin_ren V Q W R H n t l f:rename_formula f (origin V Q W R H n t l)=origin (rn f V) (rn f Q) (rn f W) (rn f R) (rn f H) (rn f n) (rn f t) (rn f l).
Proof. unfold origin;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticSelectedStampProgram.model_rename,ArithmeticGuardedStampProgram.model_rename,ArithmeticGuardedStampProgram.guarded_rename;reflexivity. Qed.
Definition origins (s o:fs):=And (origin (o 0) (o 1) (o 2) (o 3) (o 4) (s 29) (s 30) (s 31))
 (origin (o 5) (o 6) (o 7) (o 8) (o 9) (s 26) (s 17) (s 11)).
Lemma origins_ren s o f:rename_formula f (origins s o)=origins (ren f s) (ren f o).
Proof. unfold origins;cbn [rename_formula];rewrite !origin_ren;reflexivity. Qed.
Definition common_at (s:fs) B:=Add (s 13) (ArithmeticOffsetShiftEnvelopes.limit B).
Lemma common_at_ren s B f:rn f (common_at s B)=common_at (ren f s) (rn f B).
Proof. unfold common_at;cbn [rename_term];rewrite ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Definition common (s:fs) P:=common_at s (ArithmeticOffsetSubstitutionSetup.source_bound P).
Lemma common_ren s P f:rn f (common s P)=common (ren f s) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
Proof. apply common_at_ren. Qed.
Definition numeric B W C n A (i:nat):=match i with 0=>B|4=>W|19=>n|20=>C|22=>A|_=>Zero end.
Definition price B W C n A:=ArithmeticStampCopyLexicalStorage.capacity (numeric B W C n A).
Lemma price_ren B W C n A f:rn f (price B W C n A)=price (rn f B) (rn f W) (rn f C) (rn f n) (rn f A).
Proof. reflexivity. Qed.
Definition size_at (s:fs) B:=price (s 0) (common_at s B) (ArithmeticStampCopySupply.copy_cap s) (s 26) (s 22).
Lemma size_at_ren s B f:rn f (size_at s B)=size_at (ren f s) (rn f B).
Proof. unfold size_at;rewrite price_ren,common_at_ren,ArithmeticStampCopySupply.cap_rename;reflexivity. Qed.
Definition size (s:fs) P:=size_at s (ArithmeticOffsetSubstitutionSetup.source_bound P).
Lemma size_ren s P f:rn f (size s P)=size (ren f s) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
Proof. apply size_at_ren. Qed.
Definition cells_at (s o:fs) B C R O S H (i:nat):=match i with
 |0|1|2|3|17|22|23|24|25=>s i
 |4=>common_at s B|5=>R|6=>O|9=>size_at s B|10=>S|11=>o 0|12=>o 1|13=>o 2|14=>o 3|15=>o 4|16=>H|18=>s 11|19=>s 26
 |20=>ArithmeticStampCopySupply.copy_cap s|21=>C|26=>s 27|27=>s 10|28=>s 12|29=>o 5|30=>o 6|31=>o 7|32=>o 8|33=>o 9|34=>s 13|35=>s 14|_=>Zero end.
Definition cells (s o:fs) P:=cells_at s o (ArithmeticOffsetSubstitutionSetup.source_bound P).
Definition scoped (s:fs) B T:=And (original B T (Succ B)) (And (Le (s 0) B) (ArithmeticCheckerFacts.fact T (Succ B) ArithmeticCheckerProgram.Scope [s 26;s 17])).
Lemma scoped_ren s B T f:rename_formula f (scoped s B T)=scoped (ren f s) (rn f B) (rn f T).
Proof. unfold scoped;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
End ArithmeticStampCopyGuardedSource.
Print Assumptions ArithmeticStampCopyGuardedSource.size_ren.
