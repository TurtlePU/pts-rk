(** Instantiate the simultaneous square at one scoped body and argument.
    A handler transports these two scope facts through all later witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSquareAt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionSquare.ArithmeticSuperdevelopmentSubstitutionSquare.
Definition scoped T d n b x:=And (fact T d Scope [Succ n;b]) (fact T d Scope [n;x]).
Definition guarded W D R m T d n b c x y u v:=Imp (scoped T d n b x) (point W D R m n b c x y u v).
Definition law W D R m T d L:=alls 7 L (guarded (up 7 W) (up 7 D) (up 7 R) (up 7 m) (up 7 T) (up 7 d) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma scoped_rename T d n b x f:rename_formula f (scoped T d n b x)=scoped (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f b) (rename_term f x).
Proof. unfold scoped;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma guarded_rename W D R m T d n b c x y u v f:rename_formula f (guarded W D R m T d n b c x y u v)=guarded (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f b) (rename_term f c) (rename_term f x) (rename_term f y) (rename_term f u) (rename_term f v).
Proof. unfold guarded;cbn [rename_formula];rewrite scoped_rename,point_rename;reflexivity. Qed.
Lemma law_rename W D R m T d L f:rename_formula f (law W D R m T d L)=law (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d) (rename_term f L).
Proof. unfold law;rewrite all_block_rename,guarded_rename,!up_rename;reflexivity. Qed.
Lemma guarded_subst W D R m T d n b c x y u v f:subst_formula f (guarded W D R m T d n b c x y u v)=guarded (subst_term f W) (subst_term f D) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f d) (subst_term f n) (subst_term f b) (subst_term f c) (subst_term f x) (subst_term f y) (subst_term f u) (subst_term f v).
Proof. unfold guarded,scoped;cbn [subst_formula];rewrite !fact_subst,point_subst;reflexivity. Qed.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition at_source G W D R m L n b x:=forall K f,move G K f->forall c y u v,fields K (rename_term f L) [v;u;y;rename_term f x;c;rename_term f b;rename_term f n]->
 derives K (point (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f b) c (rename_term f x) y u v).
Definition plain G W D R m L n b x (E:derives G (square W D R m L)):at_source G W D R m L n b x.
Proof.
 intros K f mv c y u v B;pose proof (mv _ E) as S;rewrite square_rename in S.
 pose proof (assigned 7 K _ _ (fun i=>nth i [v;u;y;rename_term f x;c;rename_term f b;rename_term f n] Zero) B S) as P;rewrite point_subst,!assign_up in P;exact P.
Defined.
Definition from_scopes G W D R m L n b x T d (E:derives G (law W D R m T d L)) (H:derives G (scoped T d n b x)):at_source G W D R m L n b x.
Proof.
 intros K f mv c y u v B;pose proof (mv _ E) as S;rewrite law_rename in S.
 pose proof (assigned 7 K _ _ (fun i=>nth i [v;u;y;rename_term f x;c;rename_term f b;rename_term f n] Zero) B S) as P;rewrite guarded_subst,!assign_up in P.
 eapply imp_elim;[exact P|pose proof (mv _ H) as A;rewrite scoped_rename in A;exact A].
Defined.
Definition carry G K f (mv:move G K f) W D R m L n b x (S:at_source G W D R m L n b x):
 at_source K (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f L) (rename_term f n) (rename_term f b) (rename_term f x).
Proof.
 intros J g h c y u v B;rewrite !rename_term_comp in *;eapply S;[|exact B].
 intros A H;pose proof (h _ (mv _ H)) as E;rewrite ArithmeticDomainSyntax.rename_formula_comp in E;exact E.
Defined.
End ArithmeticSuperdevelopmentSquareAt.
Print Assumptions ArithmeticSuperdevelopmentSquareAt.from_scopes.
