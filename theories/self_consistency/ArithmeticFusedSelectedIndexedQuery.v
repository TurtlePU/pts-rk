(** Classifier queries for the copied term at a reached individual node.
    A witness contains the original signed product judgment, both actual
    component grades, and its synchronized indexed marked copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedLookupInterfaces ArithmeticBinaryConstructors
 ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticOffsetContextData ArithmeticTypedVariable
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedContext ArithmeticFusedSelectedPathQuery ArithmeticFusedSelectedTypedMarkQuery ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation size:=ArithmeticFusedSelectedPath.capacity. Local Abbreviation reached:=ArithmeticFusedSelectedPath.reached.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.position. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation pi:=(binary TPi). Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Definition path X(w:fs)E b t l:=reached(w 14)(size(width X w))(w 1)(w 12)(w 13)E b t l.
Definition occurrence X P w N E b c n x t l u m:=And(path X w E b t l)(pos X P w N E b c n x t l u m).
Lemma path_ren X w E b t l f:rename_formula f(path X w E b t l)=path(ren f X)(rr f w)(rn f E)(rn f b)(rn f t)(rn f l).
Proof. unfold path;rewrite ArithmeticFusedSelectedPath.reached_ren,ArithmeticFusedSelectedPathStart.width_ren;reflexivity. Qed.
Lemma path_sub X w E b t l f:subst_formula f(path X w E b t l)=path(sub f X)(ss f w)(st f E)(st f b)(st f t)(st f l).
Proof. unfold path,size,ArithmeticFusedSelectedPath.key;rewrite ArithmeticFusedSelectedPath.reached_sub,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma occurrence_ren X P w N E b c n x t l u m f:rename_formula f(occurrence X P w N E b c n x t l u m)=
 occurrence(ren f X)(rp f P)(rr f w)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f t)(rn f l)(rn f u)(rn f m).
Proof. unfold occurrence;cbn[rename_formula];rewrite path_ren,ArithmeticFusedSelectedIndexedPosition.position_ren;reflexivity. Qed.
Lemma occurrence_sub X P w N E b c n x t l u m f:subst_formula f(occurrence X P w N E b c n x t l u m)=
 occurrence(sub f X)(sp f P)(ss f w)(st f N)(st f E)(st f b)(st f c)(st f n)(st f x)(st f t)(st f l)(st f u)(st f m).
Proof. unfold occurrence;cbn[subst_formula];rewrite path_sub,ArithmeticFusedSelectedIndexedPosition.position_sub;reflexivity. Qed.
(** The activation table and the persistent operator book certify the same
    original occurrence and the same physical copy. *)
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rank X:=(ArithmeticRankStampWitness.entry(obs X)(ranks X)).
Definition contents X Z P w N E b c n x t l u m T g h:=And(occurrence X P w N E b c n x t l u m)
 (And(row X Z N E t T l)(And(typ(obs X)N E t T)(And(norm(obs X)N t)(rank X N t l g h)))).
Lemma contents_ren X Z P w N E b c n x t l u m T g h f:rename_formula f(contents X Z P w N E b c n x t l u m T g h)=
 contents(ren f X)(rn f Z)(rp f P)(rr f w)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f t)(rn f l)(rn f u)(rn f m)(rn f T)(rn f g)(rn f h).
Proof. unfold contents,rank;cbn[rename_formula];rewrite occurrence_ren,ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma contents_sub X Z P w N E b c n x t l u m T g h f:subst_formula f(contents X Z P w N E b c n x t l u m T g h)=
 contents(sub f X)(st f Z)(sp f P)(ss f w)(st f N)(st f E)(st f b)(st f c)(st f n)(st f x)(st f t)(st f l)(st f u)(st f m)(st f T)(st f g)(st f h).
Proof. unfold contents,rank;cbn[subst_formula];rewrite occurrence_sub,ArithmeticFusedSelectedTypedMark.row_sub,ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity. Qed.
Definition key (s:fs):=code Zero(s 4)(s 8)(s 9)(s 13)(s 15).
Definition matrix X Z P w k(s:fs):=And(Eq k(key s))(And(contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(pi(s 10)(s 11))(s 16)(s 17))
 (grades(obs X)(s 0)(s 1)(s 10)(s 11)(s 12)(s 13)(s 14)(s 15))).
Lemma matrix_ren X Z P w k s f:rename_formula f(matrix X Z P w k s)=matrix(ren f X)(rn f Z)(rp f P)(rr f w)(rn f k)(rr f s).
Proof. unfold matrix,key;cbn [rename_formula];rewrite ArithmeticFusedSelectedQueryTable.code_ren,contents_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.
Lemma matrix_sub X Z P w k s f:subst_formula f(matrix X Z P w k s)=matrix(sub f X)(st f Z)(sp f P)(ss f w)(st f k)(ss f s).
Proof. unfold matrix,key,code,grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn [subst_formula];rewrite ArithmeticCallSyntax.invoke_subst,
 contents_sub,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst,!ArithmeticOffsetContextData.binary_subst,!ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma matrix_ext X Z P w w' k s t (F:forall j,w j=w' j)(E:forall j,j<18->s j=t j):matrix X Z P w k s=matrix X Z P w' k t.
Proof. unfold matrix,key,contents,occurrence,path,pos,ArithmeticFusedSelectedIndexedPosition.anchor,ArithmeticFusedSelectedContext.state,width,ArithmeticFusedSelectedQuerySource.box,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite F;repeat rewrite E by lia;reflexivity. Qed.
Lemma matrix_bounded X Z P w k s:bounded(matrix X Z P w k s).
Proof. unfold matrix,contents,occurrence,grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first[apply ArithmeticFusedSelectedIndexedPosition.position_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
End ArithmeticFusedSelectedIndexedQuery.
