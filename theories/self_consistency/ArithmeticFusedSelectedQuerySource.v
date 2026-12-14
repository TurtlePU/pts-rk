(** Source meaning of the physical query table for a single selected
    copy. A row retains the original typing, its synchronized table entry,
    its selected-variable guard, and the joint raw and decorated action
    on the whole application. Both child roles use this very copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticOffsetContextData ArithmeticSelectedStampWitness ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage ArithmeticStampCopyProgram
 ArithmeticApplicationGradeDecoration ArithmeticNormalizedApplicationOrigin ArithmeticRankedRedexProgram ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedApplication ArithmeticFusedSelectedQuery ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQuerySource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation select:=ArithmeticSelectedStampStorage.sel.
Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Definition box (w:fs) j:=w(8+j).
Definition values (s:fs):=app (s 17)(s 18).
Definition labels (s:fs):=stamp (s 21)(s 19)(s 20).
Definition key (funct:bool)(w s:fs):=if funct then code Zero (w 3)(s 17)(s 19)(data s 3)(data s 5)
 else code (Succ Zero)(w 3)(values s)(labels s)(data s 3)(data s 5).
Definition source X (w s:fs):=let f:=s 0 in let x:=s 1 in let T:=s 2 in let o:=data s in
 And (row X (w 2)(app f x)T(label o))(And (original X (w 0)(w 1) f x T o)
 (And (select (obs X)(selections X)(w 0)(w 4)(app f x)(label o)(w 7))
 (move (box w)(w 4)(w 5)(w 6)(app f x)(label o)(values s)(labels s)))).
Definition matrix X w bit k s:=And (Eq k(key bit w s))(source X w s).
Definition width X (w:fs):=Add (Succ(w 3))(Add (ArithmeticFusedSelectedSpineSyntax.width X)(Add(w 8)(w 10))).
Definition cap X w:=let b:=width X w in code b b b b b b.
Lemma key_ren bit w s f:rn f(key bit w s)=key bit (act f w)(act f s).
Proof. destruct bit;unfold key,code,values,labels,stamp;rewrite invoke_rename;cbn [map];rewrite ?ArithmeticBinaryConstructors.binary_rename,?pair_rename,?pair_rename;reflexivity. Qed.
Lemma key_sub bit w s f:st f(key bit w s)=key bit (repl f w)(repl f s).
Proof. destruct bit;unfold key,code,values,labels,stamp;rewrite invoke_subst;cbn [map];rewrite ?ArithmeticOffsetContextData.binary_subst,?pair_subst,?pair_subst;reflexivity. Qed.
Lemma source_ren X w s f:rename_formula f(source X w s)=source (ren f X)(act f w)(act f s).
Proof. unfold source,values,labels,select,stamp;cbn [rename_formula];rewrite row_ren,ArithmeticOriginalApplicationOccurrences.origin_ren,
 ArithmeticSelectedStampProgram.selected_rename,ArithmeticOccurrenceCopyDescent.move_ren,!ArithmeticBinaryConstructors.binary_rename,!label_ren,!pair_rename;reflexivity. Qed.
Lemma source_sub X w s f:subst_formula f(source X w s)=source (sub f X)(repl f w)(repl f s).
Proof. unfold source,values,labels,select,stamp,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;
 cbn [subst_formula];rewrite row_sub,orig_sub,ArithmeticSelectedStampProgram.selected_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;
 cbn [map];rewrite !ArithmeticOffsetContextData.binary_subst,!label_sub,!pair_subst;reflexivity. Qed.
Lemma matrix_ren X w bit k s f:rename_formula f(matrix X w bit k s)=matrix (ren f X)(act f w)bit(rn f k)(act f s).
Proof. unfold matrix;cbn [rename_formula];rewrite key_ren,source_ren;reflexivity. Qed.
Lemma matrix_sub X w bit k s f:subst_formula f(matrix X w bit k s)=matrix (sub f X)(repl f w)bit(st f k)(repl f s).
Proof. unfold matrix;cbn [subst_formula];rewrite key_sub,source_sub;reflexivity. Qed.
Lemma matrix_ext X w v bit k s t (W:forall i,w i=v i)(E:forall i,i<22->s i=t i):matrix X w bit k s=matrix X v bit k t.
Proof.
 unfold matrix,source,key,values,labels,box,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;destruct bit;
 unfold original,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked,label,data;repeat rewrite W;repeat rewrite E by lia;reflexivity.
Qed.
Lemma matrix_bounded X w bit k s:bounded (matrix X w bit k s).
Proof. unfold matrix,source,move;repeat first [apply orig_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_eq]. Qed.
Print Assumptions matrix_bounded.
End ArithmeticFusedSelectedQuerySource.
