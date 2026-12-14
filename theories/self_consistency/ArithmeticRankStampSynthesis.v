(** Every original normal typing with a sorted classifier has a graded
    decoration at its actual numerical grade in one finite EA relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticFactTransport ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticRankStampRequest ArithmeticRankStampWitness ArithmeticRankStampTransport ArithmeticRankStampInduction ArithmeticRankStampChildren
 ArithmeticRankStampNodes ArithmeticRankStampTypingNodes ArithmeticRankStampTypingView ArithmeticRankedRedexProgram ArithmeticFiniteSetActions
 ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticRankStampSynthesis.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticRankStampWitness.ArithmeticRankStampWitness ArithmeticRankStampInduction.ArithmeticRankStampInduction
 ArithmeticRankStampTypingView.ArithmeticRankStampTypingView.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation asking:=ArithmeticRankStampTypingNodes.asking.
Definition line G P Z t s (M:derives G (conditions P)) (ZG:derives G (graph P Z)) (IH:derives G (prior P Z t))
 (BG:derives G (Le (s 3) (width P))) (I:derives G (input P t s)):derives G (output P Z (s 0) t (s 3)).
Proof.
 eapply (invert G P (s 0) (s 1) t (s 2));[exact M|exact (and_left _ _ _ (and_right _ _ _ I))|].
 intros K f m k p en ed et eT data;rewrite output_ren.
 pose (Q:=rename_parameters f P);pose (V:=rename_term f Z);pose (ss:=ren f s);pose (g:=ss 3).
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ ZG) as zz;rewrite graph_ren in zz.
 pose proof (m _ IH) as ih;rewrite prior_ren in ih;pose proof (m _ I) as A;rewrite input_ren in A.
 assert (bg:derives K (Le g (width Q))) by exact (m _ BG).
 assert (nt:derives K (normal Q (p 0) (subject k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ A)];split;[apply symmetry;exact en|split;[apply symmetry;exact et|exact tt]]. }
 assert (ty:derives K (typing Q (p 0) (p 1) (subject k p) (classifier k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ A))];repeat split;first [apply symmetry;assumption|exact tt]. }
 assert (rq:derives K (asking Q (p 0) (p 1) (classifier k p) g ss)).
 { eapply ArithmeticRankStampTransport.at_request;[apply symmetry;exact en|apply symmetry;exact ed|apply symmetry;exact eT|exact (and_right _ _ _ (and_right _ _ _ A))]. }
 eapply ArithmeticRankStampTransport.at_output;[exact en|exact et|apply eq_reflexivity|].
 destruct k.
 - eapply ArithmeticRankStampTransport.at_output;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact mm|exact rq]|].
   exact (ArithmeticRankStampNodes.leaf _ false Q V _ _ _ _ Zero mm zz ty nt (zero _ _)).
 - exact (ArithmeticRankStampNodes.leaf _ true Q V _ _ _ _ g mm zz ty nt bg).
 - destruct data as [[[a b] i] rd];eapply ArithmeticRankStampTypingNodes.product;[exact mm|exact zz|exact ih|exact et|exact nt|exact ty|exact a|exact b|exact i|exact rq].
 - destruct data as [[[[a rd] u] v] y];eapply ArithmeticRankStampTypingNodes.lambda;[exact mm|exact zz|exact ih|exact et|exact nt|exact ty|exact a|exact rd|exact u|exact v|exact y|exact bg|exact rq].
 - destruct data as [[[[[fn y] l] r] c] d];eapply ArithmeticRankStampTypingNodes.application;[exact mm|exact zz|exact ih|exact et|exact nt|exact ty|exact fn|exact y|exact l|exact r|exact c|exact d|exact rq].
Qed.
Theorem rows G P Z (M:derives G (conditions P)) (ZG:derives G (graph P Z)):derives G (All (property P Z)).
Proof.
 apply all_rows;intros K f m t s h b a;eapply line;[pose proof (m _ M) as mm;rewrite conditions_rename in mm;exact mm|
 pose proof (m _ ZG) as zz;rewrite graph_ren in zz;exact zz|exact h|apply b;lia|exact a].
Qed.
Theorem synthesize G P Z n D t T c v (M:derives G (conditions P)) (ZG:derives G (graph P Z))
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t T)) (S:derives G (sorted P n D T c v)):derives G (output P Z n t v).
Proof.
 pose proof (rows G P Z M ZG) as all.
 eapply (ArithmeticRankStampChildren.classified _ P Z (Succ t));[|apply reflexive|exact N|exact TY|exact S].
 unfold prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;exact (ArithmeticDomainDeductions.fresh_all G _ all).
Qed.
Definition decorated P n t v:=BEx (ArithmeticFiniteSetActions.capacity (Succ (carrier P)))
 (And (graph (rename_parameters Datatypes.S P) (Var 0)) (output (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term t) (shift_term v))).
Lemma graph_sub P Z f:subst_formula f (graph P Z)=graph (subst_parameters f P) (subst_term f Z).
Proof. unfold graph;rewrite ArithmeticRankedRedexProgram.model_subst;reflexivity. Qed.
Lemma decorated_ren P n t v f:rename_formula f (decorated P n t v)=decorated (rename_parameters f P)
 (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold decorated,BEx;cbn [rename_formula];rewrite graph_ren,output_ren,parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition seal G P Z n t v (BZ:derives G (Le Z (ArithmeticFiniteSetActions.capacity (Succ (carrier P)))))
 (GZ:derives G (graph P Z)) (E:derives G (output P Z n t v)):derives G (decorated P n t v).
Proof. apply (ex_intro _ _ Z);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite graph_sub,output_sub,parameters_inst,!instantiate_shift_term.
 apply and_intro;[exact BZ|apply and_intro;assumption]. Defined.
Theorem construct G P n D t T c v (M:derives G (conditions P)) (N:derives G (normal P n t))
 (TY:derives G (typing P n D t T)) (S:derives G (sorted P n D T c v)):derives G (decorated P n t v).
Proof.
 pose proof (ArithmeticRankedRedexProgram.exists_model G (carrier P) (syntax_table P) (Succ (syntax_bound P))) as E.
 eapply ex_elim;[exact E|];unfold shift_formula;rewrite decorated_ren.
 eapply (seal _ (rename_parameters Datatypes.S P) (Var 0));[eapply and_left;apply here|eapply and_right;apply here|].
 eapply synthesize;[pose proof (renaming _ _ Datatypes.S M) as m;rewrite conditions_rename in m;apply under;exact m|
 eapply and_right;apply here|pose proof (renaming _ _ Datatypes.S N) as h;rewrite normal_rename in h;apply under;exact h|
 pose proof (renaming _ _ Datatypes.S TY) as h;rewrite typing_rename in h;apply under;exact h|
 pose proof (renaming _ _ Datatypes.S S) as h;rewrite sorted_rename in h;apply under;exact h].
Qed.
End ArithmeticRankStampSynthesis.
Print Assumptions ArithmeticRankStampSynthesis.synthesize.
Print Assumptions ArithmeticRankStampSynthesis.construct.
