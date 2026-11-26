(** Responses to a bounded family of source-type queries. Each query is
    about the incoming occurrence; its response observes the chosen
    post-pass term and stamp. The lambda and application roles are
    distinguished when a caller is itself returned as a function. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticRankedOccurrenceInduction
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformSweepInduction
 ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyApplicationView ArithmeticFusedOccurrenceCopyInterface
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyRequests.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation asked:=ArithmeticFusedOccurrenceCopyRoot.requested. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition mode (b:bool):=if b then Zero else Succ Zero.
Definition key Q b (p:fs) n t l i j:=test Q p (mode b)n t l i j.
Definition move_key G Q b p n t l i j T L I J (et:derives G(Eq t T))(el:derives G(Eq l L))(ei:derives G(Eq i I))(ej:derives G(Eq j J))
 (H:derives G(key Q b p n t l i j)):derives G(key Q b p n T L I J).
Proof. eapply ArithmeticUniformSweepInduction.move;[apply eq_reflexivity|apply eq_reflexivity|exact et|exact el|exact ei|exact ej|exact H]. Defined.
Lemma asked_ext b p q n t l i j (E:forall k,p k=q k):asked b (pars p)n t l i j=asked b (pars q)n t l i j.
Proof.
 unfold asked;f_equal;destruct b;[apply ArithmeticFusedOccurrenceCopyInterface.reading_ext|apply ArithmeticFusedOccurrenceCopyApplicationView.reading_ext];intros [|[|[|k]]];unfold pars,rank;repeat rewrite E;reflexivity.
Qed.
Lemma asked_ren b p n t l i j f:rename_formula f(asked b(pars p)n t l i j)=asked b(pars(ren f p))(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. unfold asked;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren;destruct b;unfold ArithmeticFusedOccurrenceCopyRoot.reading;rewrite ?ArithmeticFusedOccurrenceCopyInterface.reading_ren,?ArithmeticFusedOccurrenceCopyApplicationView.reading_ren;reflexivity. Qed.
Lemma asked_sub b p n t l i j f:subst_formula f(asked b(pars p)n t l i j)=asked b(pars(sub f p))(st f n)(st f t)(st f l)(st f i)(st f j).
Proof. unfold asked;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub;destruct b;unfold ArithmeticFusedOccurrenceCopyRoot.reading;rewrite ?ArithmeticFusedOccurrenceCopyInterface.reading_sub,?ArithmeticFusedOccurrenceCopyApplicationView.reading_sub;reflexivity. Qed.
Definition point Q b p n t l u a i j:=Imp (key Q b p n t l i j)(asked b(pars p)n u a i j).
Definition responds Q b p n t l u a:=alls 2 (rank p)(point Q b (ren(fun i=>2+i)p)(up 2 n)(up 2 t)(up 2 l)(up 2 u)(up 2 a)(Var 1)(Var 0)).
Lemma point_ext Q b p q n t l u a i j (E:forall k,p k=q k):point Q b p n t l u a i j=point Q b q n t l u a i j.
Proof. unfold point,key;rewrite (ArithmeticRankedOccurrenceInduction.test_ext Q _ q _ _ _ _ _ _ E),(asked_ext _ _ q _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren Q b p n t l u a i j f:rename_formula f(point Q b p n t l u a i j)=point Q b(ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j).
Proof. unfold point,key;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,asked_ren;destruct b;reflexivity. Qed.
Lemma point_sub Q b p n t l u a i j f:subst_formula f(point Q b p n t l u a i j)=point Q b(sub f p)(st f n)(st f t)(st f l)(st f u)(st f a)(st f i)(st f j).
Proof. unfold point,key;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,asked_sub;destruct b;reflexivity. Qed.
Lemma responds_ext Q b p q n t l u a (E:forall k,p k=q k):responds Q b p n t l u a=responds Q b q n t l u a.
Proof. unfold responds;assert (er:rank p=rank q) by(unfold rank;repeat rewrite E;reflexivity);rewrite er;f_equal;apply point_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma responds_ren Q b p n t l u a f:rename_formula f(responds Q b p n t l u a)=responds Q b(ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold responds;rewrite all_block_rename,point_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply point_ext;intro k;apply up_rename. Qed.
Lemma responds_sub Q b p n t l u a f:subst_formula f(responds Q b p n t l u a)=responds Q b(sub f p)(st f n)(st f t)(st f l)(st f u)(st f a).
Proof. unfold responds;rewrite block_subst,point_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply point_ext;intro k;apply lifted_up. Qed.
Lemma responds_bounded Q b p n t l u a:bounded(responds Q b p n t l u a).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticFusedOccurrenceCopyRoot.requested_bounded]. Qed.
Definition use G Q b p n t l u a i j (R:derives G(responds Q b p n t l u a))(I:derives G(Le i(rank p)))(J:derives G(Le j(rank p)))(K:derives G(key Q b p n t l i j)):derives G(asked b(pars p)n u a i j).
Proof.
 pose (s:=fun k=>nth k [j;i] Zero).
 assert (B:forall k,k<2->derives G(Le(s k)(rank p))) by (intros [|[|k]] H;first[exact I|exact J|lia]).
 pose proof (assigned 2 G(rank p)_ s B R) as v;rewrite point_sub,!assign_up,(point_ext Q b _ p _ _ _ _ _ _ _ (fun k=>assign_up 2 s (p k))) in v;exact (imp_elim _ _ _ v K).
Defined.
Definition introduce G Q b p n t l u a
 (go:forall K f i j,ext G K f->derives K(Le i(rank(ren f p)))->derives K(Le j(rank(ren f p)))->
 derives K(key Q b (ren f p)(rn f n)(rn f t)(rn f l)i j)->derives K(asked b(pars(ren f p))(rn f n)(rn f u)(rn f a)i j)):
 derives G(responds Q b p n t l u a).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(f:=fun i=>2+i).
 eapply (go _ f(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| | |apply here].
 all:rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia.
Defined.
End ArithmeticFusedOccurrenceCopyRequests.
Print Assumptions ArithmeticFusedOccurrenceCopyRequests.use.
