(** Genuine original product typings issue neutral classifier queries.
    All request fields fit by the original typing, marked term and the
    two independently observed component grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticTypedEnvironmentSyntax ArithmeticFiniteSets ArithmeticUniformRankedNodes ArithmeticRankedRedexCases
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedQuery
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedSelectedTypedMarkNodes ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedTypedMarkLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation book:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation predicate:=ArithmeticFusedSelectedTypedMarkQuery.predicate.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation source:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation seed:=ArithmeticFusedSelectedTypedMarkNodes.seed. Local Abbreviation typed:=ArithmeticFusedSelectedTypedMarkRules.typed.
Definition fields n D t l A B a i b j q:=nth q[n;D;t;l;A;B;a;i;b;j]Zero.
Definition issue G X Z w p n D t l A B a i b j g h (M:derives G(book X Z w(p 31)))(bound:p 30=cap X w)
 (T:derives G(ty(obs X)n D t(pi A B)))(O:derives G(payload X n D t g l h))(L:derives G(row X Z n D t(pi A B)l))(P:derives G(grades(obs X)n D A B a i b j)):
 derives G(key source true p n t l i j).
Proof.
 pose(s:=fields n D t l A B a i b j);pose(left:=and_left _ _ _ P);pose(right:=and_right _ _ _ P).
 assert(small:forall q,q<10->derives G(Le(s q)(width X))).
 { intros q q0;unfold s,fields;do 10(destruct q as [|q];[first[exact(typed _ _ _ _ _ _ 0 T)|exact(typed _ _ _ _ _ _ 1 T)|exact(typed _ _ _ _ _ _ 2 T)|
 exact(ArithmeticFusedSelectedTypedMarkRules.marked _ _ _ _ _ _ _ _ O)|exact(typed _ _ _ _ _ _ 2(and_left _ _ _ left))|exact(typed _ _ _ _ _ _ 2(and_left _ _ _ right))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ left)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ left)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ right)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ right)))]|]);lia. }
 pose(big:=fun q e=>transitive _ _ _ _ (small q e)(ArithmeticFusedSelectedQueryCopy.includes_source G X w)).
 pose(k:=code Zero n t l i j).
 assert(room:derives G(Le k(cap X w))).
 { unfold k,cap,code;repeat first[exact(big 0 ltac:(lia))|exact(big 2 ltac:(lia))|exact(big 3 ltac:(lia))|exact(big 7 ltac:(lia))|exact(big 9 ltac:(lia))|
 apply zero|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply or_right,and_intro;[apply eq_reflexivity|];eapply ArithmeticFusedSelectedQuery.install with(A:=predicate X Z).
 - change(derives G(ArithmeticFiniteSets.realizes(predicate X Z)(p 31)(Succ(p 30))));rewrite bound;exact M.
 - change(derives G(Le k(p 30)));rewrite bound;exact room.
 - rewrite ArithmeticFusedSelectedTypedMarkQuery.pred_inst;eapply(ArithmeticFusedSelectedTypedMarkQuery.put G X Z k s);[apply and_intro;[apply eq_reflexivity|apply and_intro;assumption]|exact small].
Defined.
Definition seeded G X Z w p (M:derives G(book X Z w(p 31)))(bound:p 30=cap X w):seed G source X Z p.
Proof.
 intros K f n D t x T o mv0 original owned neutral _ _ _.
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[|exact neutral].
 pose proof(mv0 _ M)as tab;rewrite ArithmeticFusedSelectedTypedMarkQuery.book_ren in tab.
 pose(typed0:=and_left _ _ _ original);pose(mark:=and_right _ _ _ (and_right _ _ _ original)).
 eapply(issue K(ren f X)(rn f Z)(rr f w)(rr f p)n D t(o 10)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(o 9)(o 11)).
 - exact tab.
 - change(rn f(p 30)=cap(ren f X)(rr f w));rewrite bound,ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity.
 - eapply and_left;eapply and_right;eapply and_right;exact typed0.
 - eapply and_left;eapply and_right;eapply and_right;exact mark.
 - exact owned.
 - eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact typed0.
Qed.
End ArithmeticFusedSelectedTypedMarkLookup.
Print Assumptions ArithmeticFusedSelectedTypedMarkLookup.seeded.
