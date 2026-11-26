(** A source application row records its complete original typing and the
    very stamp used at its parent. Indexing by subject, type and stamp
    makes successive projections independent of the chosen witnesses. *)
From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticOffsetContextData ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable
 ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedDeclarations ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticMaximumFunctionality ArithmeticTypedSourcePackets
 ArithmeticRankedRedexProgram ArithmeticFusedSelectedApplication ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation replace:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Definition app_head t:=exists_block 2 t (Eq (up 2 t)(app (Var 1)(Var 0))).
Lemma app_ren t f:rename_formula f (app_head t)=app_head (rn f t).
Proof. unfold app_head;rewrite block_rename;cbn [rename_formula];rewrite up_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma app_sub t f:subst_formula f (app_head t)=app_head (st f t).
Proof. unfold app_head;rewrite block_subst;cbn [subst_formula];rewrite lifted_up,ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Definition key t T l:=invoke Natural [t;T;l].
Definition width X:=ArithmeticRankStampWitness.carrier (obs X).
Definition size X:=key (width X)(width X)(width X).
Definition row X Z t T l:=ArithmeticCheckerFacts.fact Z (Succ(size X)) Natural [t;T;l].
Lemma key_ren t T l f:rn f (key t T l)=key (rn f t)(rn f T)(rn f l).
Proof. unfold key;rewrite invoke_rename;reflexivity. Qed.
Lemma key_sub t T l f:st f (key t T l)=key (st f t)(st f T)(st f l).
Proof. unfold key;rewrite invoke_subst;reflexivity. Qed.
Lemma size_ren X f:rn f (size X)=size (ren f X).
Proof. unfold size,width;rewrite key_ren;reflexivity. Qed.
Lemma size_sub X f:st f (size X)=size (sub f X).
Proof. unfold size,width;rewrite key_sub;reflexivity. Qed.
Lemma row_ren X Z t T l f:rename_formula f (row X Z t T l)=row (ren f X)(rn f Z)(rn f t)(rn f T)(rn f l).
Proof. unfold row;rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term map];rewrite size_ren;reflexivity. Qed.
Lemma row_sub X Z t T l f:subst_formula f (row X Z t T l)=row (sub f X)(st f Z)(st f t)(st f T)(st f l).
Proof. unfold row;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term map];rewrite size_sub;reflexivity. Qed.
Lemma label_ren o f:rn f (label o)=label (act f o).
Proof. unfold label,ArithmeticRankedRedexProgram.app_stamp;rewrite !pair_rename;reflexivity. Qed.
Lemma label_sub o f:st f (label o)=label (replace f o).
Proof. unfold label,ArithmeticRankedRedexProgram.app_stamp;rewrite !pair_subst;reflexivity. Qed.
Lemma orig_bounded X n D f x T o:bounded (orig X n D f x T o).
Proof. unfold orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked,
 ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticMaximumFunctionality.view,payload,ArithmeticRankStampWitness.payload,
 all_selected,point;repeat first [apply ArithmeticSelectedDeclarations.tracks_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply alls_bounded|constructor]. Qed.
Lemma orig_sub X n D f x T o z:subst_formula z (orig X n D f x T o)=orig (sub z X)(st z n)(st z D)(st z f)(st z x)(st z T)(replace z o).
Proof.
 unfold orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked,
 ArithmeticRankedLookupInterfaces.grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number,ArithmeticMaximumFunctionality.view;
 cbn [subst_formula];rewrite !ArithmeticHereditaryNormalSyntax.normal_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst,
 !ArithmeticTypedSourcePackets.read_subst,!payload_sub,!ArithmeticOffsetContextData.binary_subst,!ArithmeticTypedVariable.unary_subst;
 cbn [map subst_term];unfold ArithmeticRankedRedexProgram.app_stamp;rewrite !pair_subst;reflexivity.
Qed.
Definition data (s:fs) j:=s(3+j).
Definition check X n D k (s:fs):=And (Eq k(key (app (s 0)(s 1))(s 2)(label(data s))))(orig X n D (s 0)(s 1)(s 2)(data s)).
Definition next (s:fs):=key (s 0)(pi(data s 0)(data s 1))(data s 10).
Lemma check_ren X n D k s f:rename_formula f (check X n D k s)=check (ren f X)(rn f n)(rn f D)(rn f k)(act f s).
Proof. unfold check;cbn [rename_formula];rewrite key_ren,ArithmeticBinaryConstructors.binary_rename,label_ren,ArithmeticOriginalApplicationOccurrences.origin_ren;reflexivity. Qed.
Lemma check_sub X n D k s f:subst_formula f (check X n D k s)=check (sub f X)(st f n)(st f D)(st f k)(replace f s).
Proof. unfold check;cbn [subst_formula];rewrite key_sub,ArithmeticOffsetContextData.binary_subst,label_sub,orig_sub;reflexivity. Qed.
Lemma next_ren s f:rn f (next s)=next (act f s).
Proof. unfold next;rewrite key_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma next_sub s f:st f (next s)=next (replace f s).
Proof. unfold next;rewrite key_sub,ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma check_ext X n D k s t (E:forall j,j<17->s j=t j):check X n D k s=check X n D k t.
Proof. unfold check,orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked,label,data;
 repeat rewrite E by lia;reflexivity. Qed.
End ArithmeticFusedSelectedSpineSyntax.
Print Assumptions ArithmeticFusedSelectedSpineSyntax.orig_bounded.
