(** One finite Separation splits every enlarged reachable request into
    an old reachable request or a syntactically inert operator. The
    result applies to any length of registered passes and offsets. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteComprehension ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers
 ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineRegistered ArithmeticFusedOccurrenceCopySpineImage ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineSplit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive. Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation book:=ArithmeticFusedOccurrenceCopySpineImage.book. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Abbreviation point:=ArithmeticFusedOccurrenceCopyQuerySpan.point. Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws.
Definition joined Q p (_:term)n t l i j:=Or(eligible p t)(span Q p n t l i j).
Definition image Q:=ArithmeticRankedOccurrenceInduction.Motive(joined Q)
 (fun p d n t l i j=>ltac:(apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticFusedOccurrenceCopyQuerySpan.span_bounded]))
 (fun p q d n t l i j E=>ltac:(unfold joined;rewrite(ArithmeticFusedOccurrenceCopySpineDemand.eligible_ext p q _ E),(ArithmeticFusedOccurrenceCopyQuerySpan.span_ext Q p q _ _ _ _ _ E);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold joined;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren,ArithmeticFusedOccurrenceCopyQuerySpan.span_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold joined;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_sub,ArithmeticFusedOccurrenceCopyQuerySpan.span_sub;reflexivity)).
Definition room G p(s:fs):=forall h,h<7->derives G(Le(s h)(rank p)).
Definition seed G Q p n t l i j(N:derives G(Le n(rank p)))(T:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))
 (H:derives G(key(canon(grant Q))true p n t l i j)):derives G(joined Q p Zero n t l i j).
Proof.
 eapply or_elim;[exact H| |].
 - apply or_right;eapply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[apply under;exact N|apply under;exact T|apply under;exact L|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply and_right;apply here].
 - match goal with |-derives (?P::?K) _=>pose(now:=here K P)end.
   eapply or_elim;[eapply and_left;exact now| |apply or_left;eapply and_right;apply here].
   apply or_right;eapply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[do 2 apply under;exact N|do 2 apply under;exact T|do 2 apply under;exact L|].
   apply or_right,and_intro;[apply here|apply under;eapply and_right;exact now].
Defined.
Definition store G Q p i j Z s h t l (B:derives G(book(image Q)p i j Z))(C:room G p s)(a:h<7)(b:t<7)(c:l<7):
 derives G(joined Q p Zero(s h)(s t)(s l)i j)->derives G(mem Z(code(s h)(s t)(s l))).
Proof. exact(ArithmeticFusedOccurrenceCopySpineImage.insert G(image Q)p i j Z(s h)(s t)(s l)B(C h a)(C t b)(C l c)). Defined.
Definition open0 G Q p i j Z s(B:derives G(book(image Q)p i j Z))(C:room G p s):
 derives G(mem Z(code(s 0)(s 1)(s 2)))->derives G(joined Q p Zero(s 0)(s 1)(s 2)i j).
Proof. exact(ArithmeticFusedOccurrenceCopySpineImage.read G(image Q)p i j Z(s 0)(s 1)(s 2)B(C 0 ltac:(lia))(C 1 ltac:(lia))(C 2 ltac:(lia))). Defined.
Definition step G Q p q i j Z s(B:derives G(book(image Q)p i j Z))(C:room G p s)(R:derives G(ready p q)):derives G(point(grant Q)p Z i j s).
Proof.
 apply and_intro.
 - apply imp_intro;eapply(store _ Q p i j Z s 0 1 2);[apply under;exact B|intros h r;apply under;apply C;exact r|lia|lia|lia|].
   eapply seed;[apply under;apply C;lia|apply under;apply C;lia|apply under;apply C;lia|apply here].
 - apply and_intro;apply imp_intro,imp_intro.
   all:match goal with |-derives (?old::?op::?K) _=>set(J:=old::op::K);pose(e:=under (op::K)old op(here K op));pose(inp:=here (op::K)old);assert(b0:derives J(book(image Q)p i j Z))by(do 2 apply under;exact B);assert(rooms:room J p s)by(intros h c;do 2 apply under;apply C;exact c);pose(prev:=open0 J Q p i j Z s b0 rooms inp)end.
   + eapply(store J Q p i j Z s 3 4 2 b0 rooms ltac:(lia)ltac:(lia)ltac:(lia));eapply or_elim;[exact prev| |].
     * apply or_left;eapply(ArithmeticFusedOccurrenceCopySpineRegistered.shift _ p(s 5)(s 6)(s 1)(s 4));[apply under;exact(rooms 5 ltac:(lia))|apply under;exact(rooms 6 ltac:(lia))|apply under;exact(rooms 4 ltac:(lia))|apply under;eapply and_left;do 2 eapply and_right;exact e|apply here].
     * apply or_right;eapply(ArithmeticFusedOccurrenceCopyQuerySpan.step _ Q p i j s);[intros h c;apply under;apply rooms;exact c|apply under;eapply and_left;exact e|apply under;eapply and_left;do 2 eapply and_right;exact e|apply under;eapply and_left;eapply and_right;exact e|apply under;do 3 eapply and_right;exact e|apply here].
   + eapply(store J Q p i j Z s 0 4 5 b0 rooms ltac:(lia)ltac:(lia)ltac:(lia));eapply or_elim;[exact prev| |].
     * apply or_left;eapply ArithmeticFusedOccurrenceCopySpineRegistered.sweep;[do 3 apply under;exact R|apply under;eapply and_left;exact e|apply here].
     * apply or_right;eapply(ArithmeticFusedOccurrenceCopyQuerySpan.pass _ Q p i j s);[intros h c;apply under;apply rooms;exact c|apply under;eapply and_left;exact e|apply under;eapply and_right;exact e|apply here].
Defined.
Theorem closed G Q p q i j Z(B:derives G(book(image Q)p i j Z))(R:derives G(ready p q)):derives G(laws(grant Q)p Z i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun h=>7+h);pose(m:=fun X(v:derives G X)=>ArithmeticBoundedQuantifierBlocks.push 7(rank p)G X v).
 unfold ArithmeticClauseFormula.up;eapply(step _ Q(ren f p)(ren f q)(rn f i)(rn f j)(rn f Z)Var).
 - pose proof(m _ B)as b;unfold ArithmeticQuantifierBlocks.raise in b;rewrite ArithmeticFusedOccurrenceCopySpineImage.book_ren in b;exact b.
 - intros h c;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact c.
 - pose proof(m _ R)as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite ArithmeticLiftedPassStorage.ready_ren in r;exact r.
Qed.
Theorem split G Q p q n t l i j(N:derives G(Le n(rank p)))(T:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))(R:derives G(ready p q))
 (H:derives G(span(grant Q)p n t l i j)):derives G(joined Q p Zero n t l i j).
Proof.
 change(derives G(test(image Q)p Zero n t l i j));eapply(ArithmeticFusedOccurrenceCopySpineImage.fresh G(image Q)p i j);intros J f Z mv z b;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 eapply(ArithmeticFusedOccurrenceCopySpineImage.read J(image Q)(ren f p)(rn f i)(rn f j)Z(rn f n)(rn f t)(rn f l)b);[rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _ N)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _ T)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _ L)|].
 pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren in h;pose proof(mv _ R)as r;rewrite ArithmeticLiftedPassStorage.ready_ren in r.
 exact(ArithmeticFusedOccurrenceCopyQuerySpan.specialize J(grant Q)(ren f p)_ _ _ _ _ Z z h(closed J Q(ren f p)(ren f q)(rn f i)(rn f j)Z b r)).
Qed.
End ArithmeticFusedOccurrenceCopySpineSplit.
Print Assumptions ArithmeticFusedOccurrenceCopySpineSplit.split.
