(** Adding all literal lambdas and zero-budget occurrences to a
    candidate set preserves its two physical closure rules. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks
 ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyTree ArithmeticFiniteComprehension
 ArithmeticDevelopedQueryFilter ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticDevelopedObservedNode
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticLiftedPassRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFilteredEdges.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation book:=ArithmeticDevelopedQueryFilter.book.
Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now. Local Abbreviation off:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Local Abbreviation swept:=ArithmeticLiftedPassRows.edge. Local Abbreviation obs:=ArithmeticUniformStampObservers.models.
Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws. Local Abbreviation point:=ArithmeticFusedOccurrenceCopyQuerySpan.point.
Local Abbreviation key Q:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyCanonicalQuery.motive Q)true).
Local Ltac weak H:=first[exact H|apply under;weak H].
Definition map_set G D V R Z T n t l m u a(B:derives G(book D V R Z T))(bs:derives G(Le n D))(bt:derives G(Le t D))(bl:derives G(Le l D))
 (bm:derives G(Le m D))(bu:derives G(Le u D))(ba:derives G(Le a D))(base:derives G(Imp(mem Z(code n t l))(mem Z(code m u a))))
 (flow:derives G(Imp(inc V R n t l)(inc V R m u a))):derives G(Imp(mem T(code n t l))(mem T(code m u a))).
Proof.
 apply imp_intro;pose(h:=mem T(code n t l)).
 eapply or_elim;[exact(ArithmeticDevelopedQueryFilter.split (h::G)D V R Z T n t l(under _ _ _ B)(under _ _ _ bs)(under _ _ _ bt)(under _ _ _ bl)(here G h))| |].
 - eapply(ArithmeticDevelopedQueryFilter.inherit _ D V R Z T m u a);[weak B|weak bm|weak bu|weak ba|eapply imp_elim;[weak base|apply here]].
 - eapply(ArithmeticDevelopedQueryFilter.insert _ D V R Z T m u a);[weak B|weak bm|weak bu|weak ba|eapply imp_elim;[weak flow|apply here]].
Qed.
Definition node G Q P p q R Z Y U K base large i j (s:nat->term)
 (b:bank G p R Z Y U K)(M:derives G(obs p))(passes:derives G(ready p q))(B:derives G(book(rank p)(cap p)Z base large))
 (bounds:forall h,h<7->derives G(Le(s h)(rank p)))(law:derives G(laws P p base i j))
 (seeds:derives G(Imp(key Q p(s 0)(s 1)(s 2)i j)(Or(inc(cap p)Z(s 0)(s 1)(s 2))(key P p(s 0)(s 1)(s 2)i j)))):derives G(point Q p large i j s).
Proof.
 pose(rule:=ArithmeticFusedOccurrenceCopyQuerySpan.apply_laws G P p base i j s bounds law).
 apply and_intro.
 - apply imp_intro;pose(all0:=imp_elim _ _ _ (under _ _ _ seeds)(here _ _)).
   eapply or_elim;[exact all0|eapply(ArithmeticDevelopedQueryFilter.insert _ (rank p)(cap p)Z base large)|eapply(ArithmeticDevelopedQueryFilter.inherit _ (rank p)(cap p)Z base large)];try (weak B);try (do 2 apply under;apply bounds;lia).
   + apply here.
   + eapply imp_elim;[do 2 apply under;exact(and_left _ _ _ rule)|apply here].
 - apply and_intro;apply imp_intro.
   + match goal with |-derives (?guard::?rest) _=>pose(y:=here rest guard)end.
     pose(edge:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ y))). pose(target:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ y))).
     eapply(map_set _ (rank p)(cap p)Z base large (s 0)(s 1)(s 2)(s 3)(s 4)(s 2));try (apply under;exact B);try(apply under;apply bounds;lia).
     * eapply imp_elim;[apply under;eapply and_left;eapply and_right;exact rule|exact y].
     * apply imp_intro;match goal with |-derives ?J _=>assert(bank0:bank J p R Z Y U K)by(destruct b;constructor;do 2 apply under;assumption)end.
       eapply(ArithmeticDevelopedNormalClass.shift _ p R Z Y U K(s 0)(s 1)(s 2)(s 5)(s 6)(s 3)(s 4)bank0);[weak M|weak edge|weak target|apply here].
   + match goal with |-derives (?guard::?rest) _=>pose(y:=here rest guard)end.
     eapply(map_set _ (rank p)(cap p)Z base large (s 0)(s 1)(s 2)(s 0)(s 4)(s 5));try (apply under;exact B);try(apply under;apply bounds;lia).
     * eapply imp_elim;[apply under;do 2 eapply and_right;exact rule|exact y].
     * apply imp_intro;match goal with |-derives ?J _=>assert(bank0:bank J p R Z Y U K)by(destruct b;constructor;do 2 apply under;assumption)end.
       eapply(ArithmeticDevelopedNormalClass.sweep _ p q R Z Y U K(s 0)(s 1)(s 2)(s 4)(s 5)bank0);[weak passes|apply under;exact(and_left _ _ _ y)|apply here].
Qed.
End ArithmeticDevelopedFilteredEdges.
Print Assumptions ArithmeticDevelopedFilteredEdges.node.
