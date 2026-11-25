(** Bounded typed environments over the unchanged syntax, normalized-typing
    and hereditary relations. The range is a formula bound, not a closure or
    normalization assertion. Normal entries retain the existing least graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.
Module ArithmeticTypedEnvironmentSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters S P)=rename_parameters S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Definition range P:=Add (syntax_bound P) (worker_bound P).
Lemma range_rename P f : rename_term f (range P)=range (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma range_subst P f : subst_term f (range P)=range (subst_parameters f P).
Proof. reflexivity. Qed.
Definition typing P n D u V:=fact (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;u;V].
Lemma typing_rename P n D u V f : rename_formula f (typing P n D u V)=typing (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold typing;rewrite fact_rename;reflexivity. Qed.
Lemma typing_subst P n D u V f : subst_formula f (typing P n D u V)=typing (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V).
Proof. unfold typing;rewrite fact_subst;reflexivity. Qed.
Lemma typing_bounded P n D u V : bounded (typing P n D u V).
Proof. apply fact_bounded. Qed.
Definition replaced P r n E A V:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;A;V].
Lemma replaced_rename P r n E A V f : rename_formula f (replaced P r n E A V)=replaced (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f A) (rename_term f V).
Proof. unfold replaced;rewrite fact_rename;reflexivity. Qed.
Lemma replaced_subst P r n E A V f : subst_formula f (replaced P r n E A V)=replaced (subst_parameters f P) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f A) (subst_term f V).
Proof. unfold replaced;rewrite fact_subst;reflexivity. Qed.
Lemma replaced_bounded P r n E A V : bounded (replaced P r n E A V).
Proof. apply fact_bounded. Qed.
Definition lookup P C i A:=fact (syntax_table P) (Succ (syntax_bound P)) Lookup [C;i;A].
Lemma lookup_rename P C i A f : rename_formula f (lookup P C i A)=lookup (rename_parameters f P) (rename_term f C) (rename_term f i) (rename_term f A).
Proof. unfold lookup;rewrite fact_rename;reflexivity. Qed.
Lemma lookup_subst P C i A f : subst_formula f (lookup P C i A)=lookup (subst_parameters f P) (subst_term f C) (subst_term f i) (subst_term f A).
Proof. unfold lookup;rewrite fact_subst;reflexivity. Qed.
Lemma lookup_bounded P C i A : bounded (lookup P C i A).
Proof. apply fact_bounded. Qed.
Definition get P E i u:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;u].
Lemma get_rename P E i u f : rename_formula f (get P E i u)=get (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. unfold get;rewrite fact_rename;reflexivity. Qed.
Lemma get_subst P E i u f : subst_formula f (get P E i u)=get (subst_parameters f P) (subst_term f E) (subst_term f i) (subst_term f u).
Proof. unfold get;rewrite fact_subst;reflexivity. Qed.
Lemma get_bounded P E i u : bounded (get P E i u).
Proof. apply fact_bounded. Qed.
Definition scoped P n k E:=fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E].
Lemma scoped_rename P n k E f : rename_formula f (scoped P n k E)=scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n k E f : subst_formula f (scoped P n k E)=scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_bounded P n k E : bounded (scoped P n k E).
Proof. apply fact_bounded. Qed.
Definition lambda_point u a b:=Eq u (binary TLam a b).
Definition lambda u:=exists_block 2 u
 (lambda_point (up 2 u) (Var 1) (Var 0)).
Definition class_point P r k C A a av:=And
 (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av])
 (And (Le av r) (typing P k C A (unary TSort a))).
Definition classified P r k C A:=exists_block 2 (range P)
 (class_point (up_parameters 2 P) (up 2 r) (up 2 k) (up 2 C) (up 2 A) (Var 1) (Var 0)).
Definition value P r n D E A u V:=And (replaced P r n E A V) (typing P n D u V).
Definition replacement P r n D E A u:=BEx (worker_bound P)
 (value (rename_parameters S P) (shift_term r) (shift_term n) (shift_term D) (shift_term E) (shift_term A) (shift_term u) (Var 0)).
Definition entry P Q r k C n D E A u:=And (replacement Q r n D E A u)
 (Imp (lambda u) (classified P r k C A)).
Definition witness_point P Q r k C n D E i A u:=And (get Q E i u) (entry P Q r k C n D E A u).
Definition witness P Q r k C n D E i A:=BEx (worker_bound Q)
 (witness_point (rename_parameters S P) (rename_parameters S Q) (shift_term r) (shift_term k) (shift_term C) (shift_term n)
 (shift_term D) (shift_term E) (shift_term i) (shift_term A) (Var 0)).
Definition point P Q r k C n D E i A:=Imp (Le (Succ i) k)
 (Imp (lookup P C i A) (witness P Q r k C n D E i A)).
Definition entries P Q r k C n D E:=alls 2 (syntax_bound P)
 (point (up_parameters 2 P) (up_parameters 2 Q) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0)).
Definition environment P Q r k C n D E:=And (scoped Q n k E)
 (And (ArithmeticHereditaryNormalSyntax.environment Q n E) (entries P Q r k C n D E)).
Lemma lambda_point_bounded u a b : bounded (lambda_point u a b).
Proof. constructor. Qed.
Lemma lambda_bounded u : bounded (lambda u).
Proof. apply exists_bounded,lambda_point_bounded. Qed.
Lemma class_point_bounded P r k C A a av : bounded (class_point P r k C A a av).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[constructor|apply typing_bounded]]. Qed.
Lemma classified_bounded P r k C A : bounded (classified P r k C A).
Proof. apply exists_bounded,class_point_bounded. Qed.
Lemma value_bounded P r n D E A u V : bounded (value P r n D E A u V).
Proof. apply bounded_and;[apply replaced_bounded|apply typing_bounded]. Qed.
Lemma replacement_bounded P r n D E A u : bounded (replacement P r n D E A u).
Proof. apply bounded_ex,value_bounded. Qed.
Lemma entry_bounded P Q r k C n D E A u : bounded (entry P Q r k C n D E A u).
Proof. apply bounded_and;[apply replacement_bounded|apply bounded_imp;[apply lambda_bounded|apply classified_bounded]]. Qed.
Lemma witness_point_bounded P Q r k C n D E i A u : bounded (witness_point P Q r k C n D E i A u).
Proof. apply bounded_and;[apply get_bounded|apply entry_bounded]. Qed.
Lemma witness_bounded P Q r k C n D E i A : bounded (witness P Q r k C n D E i A).
Proof. apply bounded_ex,witness_point_bounded. Qed.
Lemma point_bounded P Q r k C n D E i A : bounded (point P Q r k C n D E i A).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply lookup_bounded|apply witness_bounded]]. Qed.
Lemma entries_bounded P Q r k C n D E : bounded (entries P Q r k C n D E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma environment_bounded P Q r k C n D E : bounded (environment P Q r k C n D E).
Proof. apply bounded_and;[apply scoped_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply entries_bounded]]. Qed.
Lemma lambda_point_rename u a b f : rename_formula f (lambda_point u a b)=lambda_point (rename_term f u) (rename_term f a) (rename_term f b).
Proof. unfold lambda_point;cbn [rename_formula];rewrite binary_rename;reflexivity. Qed.
Lemma lambda_rename u f : rename_formula f (lambda u)=lambda (rename_term f u).
Proof. unfold lambda;rewrite block_rename,lambda_point_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma class_point_rename P r k C A a av f : rename_formula f (class_point P r k C A a av)=class_point (rename_parameters f P) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f A) (rename_term f a) (rename_term f av).
Proof. unfold class_point;cbn [rename_formula];rewrite fact_rename,typing_rename,unary_rename;reflexivity. Qed.
Lemma value_rename P r n D E A u V f : rename_formula f (value P r n D E A u V)=value (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold value;cbn [rename_formula];rewrite replaced_rename,typing_rename;reflexivity. Qed.
Lemma classified_rename P r k C A f : rename_formula f (classified P r k C A)=classified (rename_parameters f P) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f A).
Proof. unfold classified;rewrite block_rename,class_point_rename,range_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma replacement_rename P r n D E A u f : rename_formula f (replacement P r n D E A u)=replacement (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f u).
Proof. unfold replacement,BEx;cbn [rename_formula rename_term];rewrite value_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma lambda_point_subst u a b f : subst_formula f (lambda_point u a b)=lambda_point (subst_term f u) (subst_term f a) (subst_term f b).
Proof. unfold lambda_point;cbn [subst_formula];reflexivity. Qed.
Lemma lambda_subst u f : subst_formula f (lambda u)=lambda (subst_term f u).
Proof. unfold lambda;rewrite ArithmeticGroundHornSyntax.block_subst,lambda_point_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma class_point_subst P r k C A a av f : subst_formula f (class_point P r k C A a av)=class_point (subst_parameters f P) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f A) (subst_term f a) (subst_term f av).
Proof. unfold class_point;cbn [subst_formula];rewrite fact_subst,typing_subst;reflexivity. Qed.
Lemma value_subst P r n D E A u V f : subst_formula f (value P r n D E A u V)=value (subst_parameters f P) (subst_term f r) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold value;cbn [subst_formula];rewrite replaced_subst,typing_subst;reflexivity. Qed.
Lemma classified_subst P r k C A f : subst_formula f (classified P r k C A)=classified (subst_parameters f P) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f A).
Proof. unfold classified;rewrite ArithmeticGroundHornSyntax.block_subst,class_point_subst,range_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma replacement_subst P r n D E A u f : subst_formula f (replacement P r n D E A u)=replacement (subst_parameters f P) (subst_term f r) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f A) (subst_term f u).
Proof. unfold replacement,BEx;cbn [subst_formula subst_term];rewrite value_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Lemma entry_rename P Q r k C n D E A u f : rename_formula f (entry P Q r k C n D E A u)=entry (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f u).
Proof. unfold entry;cbn [rename_formula];rewrite replacement_rename,lambda_rename,classified_rename;reflexivity. Qed.
Lemma witness_point_rename P Q r k C n D E i A u f : rename_formula f (witness_point P Q r k C n D E i A u)=witness_point (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A) (rename_term f u).
Proof. unfold witness_point;cbn [rename_formula];rewrite get_rename,entry_rename;reflexivity. Qed.
Lemma witness_rename P Q r k C n D E i A f : rename_formula f (witness P Q r k C n D E i A)=witness (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A).
Proof. unfold witness,BEx;cbn [rename_formula rename_term];rewrite witness_point_rename,!parameters_shift,!rename_shift;reflexivity. Qed.
Lemma point_rename P Q r k C n D E i A f : rename_formula f (point P Q r k C n D E i A)=point (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f i) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite lookup_rename,witness_rename;reflexivity. Qed.
Lemma entries_rename P Q r k C n D E f : rename_formula f (entries P Q r k C n D E)=entries (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold entries;rewrite all_block_rename,point_rename,!up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma environment_rename P Q r k C n D E f : rename_formula f (environment P Q r k C n D E)=environment (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold environment;cbn [rename_formula];rewrite scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,entries_rename;reflexivity. Qed.
Lemma entry_subst P Q r k C n D E A u f : subst_formula f (entry P Q r k C n D E A u)=entry (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f A) (subst_term f u).
Proof. unfold entry;cbn [subst_formula];rewrite replacement_subst,lambda_subst,classified_subst;reflexivity. Qed.
Lemma witness_point_subst P Q r k C n D E i A u f : subst_formula f (witness_point P Q r k C n D E i A u)=witness_point (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A) (subst_term f u).
Proof. unfold witness_point;cbn [subst_formula];rewrite get_subst,entry_subst;reflexivity. Qed.
Lemma witness_subst P Q r k C n D E i A f : subst_formula f (witness P Q r k C n D E i A)=witness (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A).
Proof. unfold witness,BEx;cbn [subst_formula subst_term];rewrite witness_point_subst,!parameters_lift,!lift_shift;reflexivity. Qed.
Lemma point_subst P Q r k C n D E i A f : subst_formula f (point P Q r k C n D E i A)=point (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f i) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite lookup_subst,witness_subst;reflexivity. Qed.
Lemma entries_subst P Q r k C n D E f : subst_formula f (entries P Q r k C n D E)=entries (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold entries;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma environment_subst P Q r k C n D E f : subst_formula f (environment P Q r k C n D E)=environment (subst_parameters f P) (subst_parameters f Q) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold environment;cbn [subst_formula];rewrite scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,entries_subst;reflexivity. Qed.
End ArithmeticTypedEnvironmentSyntax.
Print Assumptions ArithmeticTypedEnvironmentSyntax.environment_bounded.
