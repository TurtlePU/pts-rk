(** The least bounded set of occurrences containing the genuine source
    queries for a fixed price pair and closed under physical offsets and registered decorated passes.
    Its membership formula quantifies over all bounded closed sets. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedDigits ArithmeticCheckerFacts ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedObservedNode ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyQuerySpan.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation id0:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation member:=ArithmeticFiniteComprehension.member.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation source Q:=(ArithmeticFusedOccurrenceCopyCanonicalQuery.motive Q). Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Local Abbreviation seen:=ArithmeticDevelopedObservedNode.now. Local Abbreviation swept:=ArithmeticLiftedPassRows.edge.
Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyTreeLive.cap. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition point Q p Z i j (s:fs):=And(Imp(key(source Q)true p(s 0)(s 1)(s 2)i j)(member Z(id0(s 0)(s 1)(s 2))))
 (And(Imp(And(Eq(s 3)(Add(s 0)(s 6)))(And(Le(s 5)(s 0))(And(edge p(s 5)(s 6)(s 1)(s 4))(seen p(s 3)(s 4)(s 2)))))(Imp(member Z(id0(s 0)(s 1)(s 2)))(member Z(id0(s 3)(s 4)(s 2)))))
 (Imp(And(swept p(s 0)(s 1)(s 2)(s 4)(s 5))(seen p(s 0)(s 4)(s 5)))(Imp(member Z(id0(s 0)(s 1)(s 2)))(member Z(id0(s 0)(s 4)(s 5)))))).
Definition laws Q p Z i j:=alls 7(rank p)(point Q(ren(fun k=>7+k)p)(up 7 Z)(up 7 i)(up 7 j)Var).
Definition at_set Q p n t l i j Z:=Imp(laws Q p Z i j)(member Z(id0 n t l)).
Definition span Q p n t l i j:=alls 1(cap p)(at_set Q(ren(fun k=>1+k)p)(up 1 n)(up 1 t)(up 1 l)(up 1 i)(up 1 j)(Var 0)).
Lemma point_ext Q p q Z i j s v(E:forall h,p h=q h)(H:forall h,h<7->s h=v h):point Q p Z i j s=point Q q Z i j v.
Proof. unfold point,key;repeat rewrite H by lia;rewrite(ArithmeticRankedOccurrenceInduction.test_ext(source Q)p q _ _ _ _ _ _ E),(ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p q _ _ _ _ E),(ArithmeticLiftedPassInvariant.graph_ext p q _ _ _ _ _ E),!(ArithmeticDevelopedObservedNode.now_ext p q _ _ _ E);reflexivity. Qed.
Lemma point_ren Q p Z i j s f:rename_formula f(point Q p Z i j s)=point Q(ren f p)(rn f Z)(rn f i)(rn f j)(ren f s).
Proof. unfold point,key;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,ArithmeticLiftedPassInvariant.graph_ren,!ArithmeticDevelopedObservedNode.now_ren,!ArithmeticFiniteSetActions.member_rename,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma point_sub Q p Z i j s f:subst_formula f(point Q p Z i j s)=point Q(sub f p)(st f Z)(st f i)(st f j)(sub f s).
Proof. unfold point,key;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopyOffsetEdge.edge_sub,ArithmeticLiftedPassInvariant.graph_sub,!ArithmeticDevelopedObservedNode.now_sub,!ArithmeticFiniteSetActions.member_subst,!ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma laws_ext Q p q Z i j(E:forall h,p h=q h):laws Q p Z i j=laws Q q Z i j.
Proof. unfold laws;assert (v:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite v;f_equal;apply point_ext;[intro h;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma laws_ren Q p Z i j f:rename_formula f(laws Q p Z i j)=laws Q(ren f p)(rn f Z)(rn f i)(rn f j).
Proof. unfold laws;rewrite all_block_rename,point_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply point_ext;[intro h;apply up_rename|intros h B;unfold ren;cbn [rename_term];rewrite ArithmeticClauseRenaming.lift_many_before by exact B;reflexivity]. Qed.
Lemma laws_sub Q p Z i j f:subst_formula f(laws Q p Z i j)=laws Q(sub f p)(st f Z)(st f i)(st f j).
Proof. unfold laws;rewrite block_subst,point_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply point_ext;[intro h;apply lifted_up|intros h B;apply lifts_before;exact B]. Qed.
Lemma at_set_ext Q p q n t l i j Z(E:forall h,p h=q h):at_set Q p n t l i j Z=at_set Q q n t l i j Z.
Proof. unfold at_set;rewrite(laws_ext Q p q _ _ _ E);reflexivity. Qed.
Lemma at_set_ren Q p n t l i j Z f:rename_formula f(at_set Q p n t l i j Z)=at_set Q(ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f Z).
Proof. unfold at_set;cbn [rename_formula];rewrite laws_ren,ArithmeticFiniteSetActions.member_rename,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma at_set_sub Q p n t l i j Z f:subst_formula f(at_set Q p n t l i j Z)=at_set Q(sub f p)(st f n)(st f t)(st f l)(st f i)(st f j)(st f Z).
Proof. unfold at_set;cbn [subst_formula];rewrite laws_sub,ArithmeticFiniteSetActions.member_subst,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma span_ext Q p q n t l i j(E:forall h,p h=q h):span Q p n t l i j=span Q q n t l i j.
Proof. unfold span,cap;rewrite(ArithmeticFusedOccurrenceCopyTreeLive.size_ext p q E);f_equal;apply at_set_ext;intro h;unfold ren;rewrite E;reflexivity. Qed.
Lemma span_ren Q p n t l i j f:rename_formula f(span Q p n t l i j)=span Q(ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. unfold span;rewrite all_block_rename,at_set_ren,!up_rename,ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;f_equal;apply at_set_ext;intro h;apply up_rename. Qed.
Lemma span_sub Q p n t l i j f:subst_formula f(span Q p n t l i j)=span Q(sub f p)(st f n)(st f t)(st f l)(st f i)(st f j).
Proof. unfold span;rewrite block_subst,at_set_sub,!lifted_up,ArithmeticFusedOccurrenceCopyTreeLive.cap_sub;f_equal;apply at_set_ext;intro h;apply lifted_up. Qed.
Lemma span_bounded Q p n t l i j:bounded(span Q p n t l i j).
Proof. apply alls_bounded,bounded_imp;[apply alls_bounded;unfold point|];repeat first[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticDevelopedObservedNode.now_bounded|apply bounded_le|apply bounded_eq|apply bounded_imp|apply bounded_and]. Qed.
Definition apply_laws G Q p Z i j s(rooms:forall h,h<7->derives G(Le(s h)(rank p)))(H:derives G(laws Q p Z i j)):derives G(point Q p Z i j s).
Proof. pose proof(assigned 7 G(rank p)_ s rooms H)as rule;rewrite point_sub,!assign_up,(point_ext Q _ p _ _ _ _ s)in rule;[exact rule|intro h;apply assign_up|intros h B;apply assign_before;exact B]. Defined.
Definition specialize G Q p n t l i j Z(B:derives G(Le Z(cap p)))(E:derives G(span Q p n t l i j))(H:derives G(laws Q p Z i j)):
 derives G(member Z(id0 n t l)).
Proof. pose(s:=fun _:nat=>Z);pose proof(assigned 1 G(cap p)_ s ltac:(intros;exact B)E)as e;rewrite at_set_sub,!assign_up,(at_set_ext Q _ p _ _ _ _ _ _ (fun h=>assign_up 1 s(p h)))in e;exact(imp_elim _ _ _ e H). Defined.
Definition introduce G Q p n t l i j
 (go:forall K f Z,ext G K f->derives K(Le Z(cap(ren f p)))->derives K(laws Q(ren f p)Z(rn f i)(rn f j))->derives K(member Z(id0(rn f n)(rn f t)(rn f l)))):derives G(span Q p n t l i j).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(f:=fun i=>1+i);eapply(go _ f(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| |apply here].
 rewrite <-ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia. Defined.
Theorem seed G Q p n t l i j(B:derives G(Le n(rank p)))(C:derives G(Le t(rank p)))(D:derives G(Le l(rank p)))(E:derives G(key(source Q)true p n t l i j)):
 derives G(span Q p n t l i j).
Proof. apply introduce;intros K f Z mv z H;pose(s:=fun h=>nth h[rn f n;rn f t;rn f l]Zero).
 assert (bounds:forall h,h<7->derives K(Le(s h)(rank(ren f p)))).
 { intros h b;rewrite <-ArithmeticUniformStampObservers.rank_ren;destruct h as [|[|[|h]]];first[exact(mv _ B)|exact(mv _ C)|exact(mv _ D)|destruct h;apply zero]. }
 pose proof(mv _ E)as e;unfold key in e;rewrite ArithmeticRankedOccurrenceInduction.test_rename in e;eapply imp_elim;[exact(and_left _ _ _ (apply_laws K Q(ren f p) Z(rn f i)(rn f j)s bounds H))|exact e]. Qed.
Theorem step G Q p i j s(B:forall h,h<7->derives G(Le(s h)(rank p)))(D:derives G(Eq(s 3)(Add(s 0)(s 6))))(E:derives G(edge p(s 5)(s 6)(s 1)(s 4)))(cut:derives G(Le(s 5)(s 0)))(target:derives G(seen p(s 3)(s 4)(s 2)))
 (S0:derives G(span Q p(s 0)(s 1)(s 2)i j)):derives G(span Q p(s 3)(s 4)(s 2)i j).
Proof. apply introduce;intros K f Z mv z H;pose proof(mv _ S0)as old;rewrite span_ren in old;pose proof(mv _ E)as e;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in e;pose proof(mv _ target)as obs;rewrite ArithmeticDevelopedObservedNode.now_ren in obs.
 pose (r:=and_right _ _ _ (apply_laws K Q(ren f p) Z(rn f i)(rn f j)(ren f s)ltac:(intros h hb;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _ (B h hb))) H)).
 eapply imp_elim;[eapply imp_elim;[eapply and_left;exact r|apply and_intro;[exact(mv _ D)|apply and_intro;[exact(mv _ cut)|apply and_intro;[exact e|exact obs]]]]|exact(specialize K Q(ren f p)_ _ _ _ _ Z z old H)]. Qed.
Theorem pass G Q p i j s(B:forall h,h<7->derives G(Le(s h)(rank p)))(E:derives G(swept p(s 0)(s 1)(s 2)(s 4)(s 5)))(target:derives G(seen p(s 0)(s 4)(s 5)))
 (S0:derives G(span Q p(s 0)(s 1)(s 2)i j)):derives G(span Q p(s 0)(s 4)(s 5)i j).
Proof. apply introduce;intros K f Z mv z H;pose proof(mv _ S0)as old;rewrite span_ren in old;pose proof(mv _ E)as e;rewrite ArithmeticLiftedPassInvariant.graph_ren in e;pose proof(mv _ target)as obs;rewrite ArithmeticDevelopedObservedNode.now_ren in obs.
 pose (r:=and_right _ _ _ (and_right _ _ _ (apply_laws K Q(ren f p)Z(rn f i)(rn f j)(ren f s)ltac:(intros h hb;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _ (B h hb))) H))).
 eapply imp_elim;[eapply imp_elim;[exact r|apply and_intro;[exact e|exact obs]]|exact(specialize K Q(ren f p)_ _ _ _ _ Z z old H)]. Qed.
End ArithmeticFusedOccurrenceCopyQuerySpan.
Print Assumptions ArithmeticFusedOccurrenceCopyQuerySpan.seed.
Print Assumptions ArithmeticFusedOccurrenceCopyQuerySpan.step.
Print Assumptions ArithmeticFusedOccurrenceCopyQuerySpan.pass.
