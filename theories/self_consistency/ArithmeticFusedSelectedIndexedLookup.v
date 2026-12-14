(** Issue the copied classifier's actual neutral operator query. The
    fixed table bounds come from the local source and physical copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticRankedLookupInterfaces ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax
 ArithmeticFiniteSets ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedIndexedPosition ArithmeticHereditaryNormalSyntax ArithmeticRankStampWitness ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedTable.
Module ArithmeticFusedSelectedIndexedLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation pi:=(binary TPi). Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation ord:=ArithmeticFusedSelectedTypedMarkRules.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation pred:=ArithmeticFusedSelectedIndexedTable.predicate. Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell.
Definition inputs G X P w N E b c n x t l u m (pos:derives G(ArithmeticFusedSelectedIndexedPosition.position X P w N E b c n x t l u m)):
 derives G(And(Le b(width X w))(And(Le c(width X w))(And(Le n(width X w))(And(Le x(width X w))(And(Le l(width X w))(And(Le u(width X w))(Le m(width X w)))))))).
Proof.
 pose(anchor:=and_left _ _ _ pos);pose(st:=and_right _ _ _ anchor);pose(copy:=and_right _ _ _ (and_right _ _ _ pos)).
 pose(raw:=and_left _ _ _ copy);pose(mark:=and_right _ _ _ copy).
 pose(R:=fun q=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ q raw)).
 pose(S:=fun q=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ q mark)).
 pose(old:=ArithmeticFusedSelectedTypedMark.width X);pose(v:=Add old(Add(w 8)(w 10))).
 assert(Vr:derives G(Le(w 8)v))by(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert(Vs:derives G(Le(w 10)v))by(eapply transitive;apply ArithmeticDigitBounds.extend_left).
 assert(b0:derives G(Le b c))by(eapply right_equality;[apply symmetry;eapply and_left;exact anchor|apply ArithmeticDigitBounds.extend_left]).
 pose(bb:=transitive _ _ _ _ b0(R 0)).
 assert(RG:derives G(Le(w 8)(width X w)))by(eapply transitive;[exact Vr|apply ArithmeticDigitBounds.extend_left]).
 assert(SG:derives G(Le(w 10)(width X w)))by(eapply transitive;[exact Vs|apply ArithmeticDigitBounds.extend_left]).
 repeat apply and_intro;first[exact(transitive _ _ _ _ bb RG)|exact(transitive _ _ _ _ (R 0)RG)|exact(transitive _ _ _ _ (R 1)RG)|
 exact(transitive _ _ _ _ (S 3)SG)|exact(transitive _ _ _ _ (R 3)RG)|exact(transitive _ _ _ _ (S 4)SG)|idtac].
 eapply left_equality;[apply symmetry;eapply and_left;eapply and_right;exact st|apply ArithmeticAdditionOrder.monotone;[apply successor_right,reflexive|exact(transitive _ _ _ _ bb Vr)]].
Qed.
Definition cells N E b c n x t l u m A B a i z j g h q:=nth q[N;E;b;c;n;x;t;l;u;m;A;B;a;i;z;j;g;h]Zero.
Theorem at_node G X Z P w p N E b c n x t l u m A B a i z j (M:derives G(book X Z P w(p 29)))(limit:p 30=cap X w)
 (O:derives G(occ X P w N E b c n x t l u m))(H:derives G(row X Z N E t(pi A B)l))(T:derives G(ty(obs X)N E t(pi A B)))(D:derives G(grades(obs X)N E A B a i z j)){g h}
 (normal:derives G(ArithmeticHereditaryNormalSyntax.normal(obs X)N t))(rk:derives G(ArithmeticRankStampWitness.entry(obs X)(ranks X)N t l g h)):
 derives G(cell p Zero n u m i j).
Proof.
 pose(s:=cells N E b c n x t l u m A B a i z j g h);pose(R:=inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ O));pose(L:=and_left _ _ _ D);pose(K:=and_right _ _ _ D).
 assert(small:forall q,q<18->derives G(Le(s q)(width X w))).
 { intros q hi;unfold s,cells;do 18(destruct q as [|q];[first[solve[let rec pick H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H)in pick r] in pick R]|
 eapply transitive;[|apply ArithmeticFusedSelectedQueryCopy.includes_source];first[exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 4 rk)|exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 rk)|exact(ord _ _ _ _ _ _ 0 T)|exact(ord _ _ _ _ _ _ 1 T)|exact(ord _ _ _ _ _ _ 2 T)|
 exact(ord _ _ _ _ _ _ 2(and_left _ _ _ L))|exact(ord _ _ _ _ _ _ 2(and_left _ _ _ K))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ L)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ L)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ K)))|
 exact(ArithmeticRankStampNodes.capacity _ _ _ (ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ K)))]]|]);lia. }
 pose(k:=code Zero n u m i j).
 assert(fit:derives G(Le k(cap X w)))by(unfold k,cap,code;repeat first[exact(small 4 ltac:(lia))|exact(small 8 ltac:(lia))|exact(small 9 ltac:(lia))|
 exact(small 13 ltac:(lia))|exact(small 15 ltac:(lia))|apply zero|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]).
 eapply ArithmeticFusedSelectedQuery.install with(A:=pred X Z P w).
 - rewrite limit;exact M.
 - rewrite limit;exact fit.
 - rewrite ArithmeticFusedSelectedIndexedTable.pred_inst;eapply(ArithmeticFusedSelectedIndexedTable.put G X Z P w k s);[apply and_intro;[apply eq_reflexivity|apply and_intro;[repeat first[exact O|exact H|exact T|exact normal|exact rk|apply and_intro]|exact D]]|exact small].
Qed.
End ArithmeticFusedSelectedIndexedLookup.
Print Assumptions ArithmeticFusedSelectedIndexedLookup.at_node.
