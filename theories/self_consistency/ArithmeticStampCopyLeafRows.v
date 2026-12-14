(** Install decoration copies at each original leaf, keeping the original
    variable index and its actual trichotomy branch. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalConstructors ArithmeticOperationLeaves ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionVariable ArithmeticRankedSubstitutionLeaves ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyProgram ArithmeticStampCopyCases ArithmeticStampCopyStorage ArithmeticStampCopyResult ArithmeticStampCopyFrame.
Module ArithmeticStampCopyLeafRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyStorage.ArithmeticStampCopyStorage ArithmeticStampCopyFrame.ArithmeticStampCopyFrame.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation cvar:=ArithmeticStampCopyProgram.VarLeaf.
Local Abbreviation csort:=ArithmeticStampCopyProgram.SortLeaf.
Local Abbreviation row:=ArithmeticStampCopyResult.copied.
Local Abbreviation fs:=(nat->term).
Definition slots (p s:fs) k i (a:nat):=match a with 0=>p 11|1=>k|3=>s 2|4=>i|7=>s 3|_=>Zero end.
Definition sort_row G p s k j m x u (F:rq G p (Leaf false) s k j m x u) (T:tables G p):
 derives G (row p k (source (Leaf false) s) Zero Zero).
Proof.
 eapply (install G p csort (slots p s k Zero) T).
 - intros [|[|[|[|i]]]] e;cbn [slots];first [apply arg|exact (bcut _ _ _ _ _ _ _ _ _ F)|apply zero|exact (blocal _ _ _ _ _ _ _ _ _ F 2 ltac:(cbn;lia))|cbn in e;lia].
 - apply arg.
 - exact (bcut _ _ _ _ _ _ _ _ _ F).
 - exact (bfield _ _ _ _ _ _ _ _ _ F 2).
 - apply zero.
 - apply zero.
 - apply eq_reflexivity.
 - exact tt.
Defined.
Definition var_row G p s k j m x u o i (F:rq G p (Leaf true) s k j m x u) (T:tables G p)
 (ib:derives G (Le i (scalar p)))
 (N:derives G (ArithmeticCheckerFacts.fact (p 14) (Succ(p 13)) Natural [s 2;ArithmeticStampCopyProgram.index_for o (slots p s k i)]))
 (C:derives G (ArithmeticStampCopyCases.constraints (cvar o) (slots p s k i))):
 derives G (row p k (source (Leaf true) s) (s 3) (ArithmeticStampCopyProgram.result (cvar o) (slots p s k i))).
Proof.
 pose proof (install G p (cvar o) (slots p s k i) T) as add.
 destruct o;apply add;try exact (arg G p);try exact (bcut _ _ _ _ _ _ _ _ _ F);try exact (bfield _ _ _ _ _ _ _ _ _ F 2);try exact (bfield _ _ _ _ _ _ _ _ _ F 3);try exact C;try exact N.
 all: intros [|[|[|[|[|[|[|[|a]]]]]]]] e;cbn [slots] in *;try (cbn in e;lia);first [apply arg|exact (bcut _ _ _ _ _ _ _ _ _ F)|apply zero|exact (blocal _ _ _ _ _ _ _ _ _ F 2 ltac:(cbn;lia))|exact (bfield _ _ _ _ _ _ _ _ _ F 3)|exact ib].
Defined.
Theorem run G p bit s k j m x u (F:rq G p (Leaf bit) s k j m x u) (T:tables G p):derives G (target p (Leaf bit) s k m u).
Proof.
 destruct bit.
 - eapply (ArithmeticRankedSubstitutionVariable.observe G (p 13) (p 14) k x (s 2) u);[exact (ArithmeticRankedSubstitutionFrame.operation_model (ArithmeticRankedSubstitutionFrame.setup (ArithmeticRankedSubstitutionRequest.node F)))|exact (ArithmeticRankedSubstitutionRequest.substitution F)| |].
   + intros K f higher i name v N C E;rewrite target_rename;pose (p':=ren f p);pose (s':=ren f s);pose (k':=rename_term f k);pose (T':=lift G p K f v T);pose (F':=ArithmeticRankedSubstitutionRequest.lift G p _ s k j m x u K f v F).
     eapply ArithmeticStampCopyResult.pack;[exact (ArithmeticRankedSubstitutionLeaves.copy_at _ _ true _ _ _ _ _ _ name F' E)|].
     destruct higher;[eapply (var_row K p' s' k' _ _ _ _ Gt i F' T')|eapply (var_row K p' s' k' _ _ _ _ Lt i F' T')];first [exact N|eapply bnumeral;exact N|apply and_intro;[exact C|apply eq_reflexivity]].
   + intros K f v N E;rewrite target_rename;pose (F':=ArithmeticRankedSubstitutionRequest.lift G p _ s k j m x u K f v F);eapply ArithmeticStampCopyResult.pack;[exact (ArithmeticRankedSubstitutionLeaves.hit_at _ _ _ _ _ _ _ _ F' N E)|].
     eapply (var_row _ (ren f p) (ren f s) (rename_term f k) _ _ _ _ Datatypes.Eq Zero F' (lift _ _ _ _ v T));[apply zero|exact N|apply eq_reflexivity].
 - eapply ArithmeticStampCopyResult.pack;[eapply (ArithmeticRankedSubstitutionLeaves.copy_at _ _ false _ _ _ _ _ _ (s 2) F);eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (ArithmeticRankedSubstitutionFrame.operation_model (ArithmeticRankedSubstitutionFrame.setup (ArithmeticRankedSubstitutionRequest.node F)))|exact (ArithmeticRankedSubstitutionRequest.substitution F)]|exact (sort_row _ _ _ _ _ _ _ _ F T)].
Qed.
End ArithmeticStampCopyLeafRows.
Print Assumptions ArithmeticStampCopyLeafRows.run.
