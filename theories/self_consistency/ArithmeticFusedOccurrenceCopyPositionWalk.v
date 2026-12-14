(** Root and child introduction for the synchronized occurrence table.
    Its size depends only on the original rank carrier. The prefix
    address stays within the original source by constructor arithmetic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticStructuralCallBounds ArithmeticCallBounds
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyAddress.
Module ArithmeticFusedOccurrenceCopyPositionWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyPosition.key.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyPosition.args. Local Abbreviation at0:=ArithmeticFusedOccurrenceCopyPosition.at0. Local Abbreviation live:=ArithmeticFusedOccurrenceCopyPosition.addressed.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation label:=ArithmeticFusedOccurrenceCopyPosition.label.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation next:=ArithmeticBinaryConstructors.next. Local Abbreviation first:=ArithmeticFusedOccurrenceCopyAddress.first. Local Abbreviation second:=ArithmeticFusedOccurrenceCopyAddress.second.
Definition capacity G B:derives G(Le B(size B)).
Proof. exact(ArithmeticCallBounds.call_field G Context(args B B B B B B B B B B)0). Defined.
Definition bound G B t l u b a k x e y c(T:derives G(Le t B))(L:derives G(Le l B))(U:derives G(Le u B))(N:derives G(Le b B))(A:derives G(Le a B))
 (K:derives G(Le k B))(X:derives G(Le x B))(E:derives G(Le e B))(Y:derives G(Le y B))(C:derives G(Le c B)):derives G(Le(key t l u b a k x e y c)(size B)).
Proof. unfold key,size,ArithmeticFusedOccurrenceCopyPosition.key,invoke,args;cbn [tuple_term];repeat first[assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Theorem root G B Z t l u b(M:derives G(model(size B)Z))(T:derives G(Le t B))(L:derives G(Le l B))(U:derives G(Le u B))(N:derives G(Le b B)):
 derives G(live Z(size B)t l u b Zero Zero t l u b).
Proof.
 pose(s:=fun i=>nth i[t;l;u;b]Zero);apply and_intro;[|apply ArithmeticFusedOccurrenceCopyAddress.start].
 eapply(ArithmeticFusedOccurrenceCopyPosition.install G(size B)Z ArithmeticFusedOccurrenceCopyPosition.Root s M).
 - intros h _;eapply transitive;[|apply capacity];do 4(destruct h as[|h];[first[exact T|exact L|exact U|exact N]|]);destruct h;apply zero.
 - apply bound;first[assumption|apply zero].
 - exact tt.
Qed.
Definition address (right:bool) (s:fs):=if right then second(s 4)(s 6)else first(s 4).
Definition cut m (right:bool)(s:fs):=if right then next m(s 5)else s 5.
Definition child(right:bool)(s:fs)i:=if right then s(S i)else s i.
Definition position Z B m(s:fs):=live Z(size B)(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)
 (binary(tag m)(s 6)(s 7))(label m(s 10)(s 11)(s 8)(s 9))(binary(tag m)(s 12)(s 13))(label m(s 16)(s 17)(s 14)(s 15)).
Definition down Z B m right(s:fs):=live Z(size B)(s 0)(s 1)(s 2)(s 3)(address right s)(cut m right s)(child right s 6)(child right s 8)(child right s 12)(child right s 14).
Theorem descend G B Z m side s(M:derives G(model(size B)Z))(rooms:forall j,j<18->derives G(Le(s j)B))(C:derives G(Le(cut m side s)B))
 (P:derives G(position Z B m s)):derives G(down Z B m side s).
Proof.
 pose(children:=ArithmeticFusedOccurrenceCopyAddress.children G(s 0)(s 4)(tag m)(s 6)(s 7)(and_right _ _ _ P)).
 assert (span:derives G(ArithmeticFusedOccurrenceCopyAddress.span(s 0)(address side s)(child side s 6)))by(destruct side;[eapply and_right|eapply and_left];exact children).
 pose(small:=transitive _ _ _ _ (ArithmeticFusedOccurrenceCopyAddress.contained _ _ _ _ span)(rooms 0 ltac:(lia))).
 assert (arity:forall side,ArithmeticFusedOccurrenceCopyPosition.arity(ArithmeticFusedOccurrenceCopyPosition.Child m side)<=18)by(intros [];destruct m;vm_compute;lia).
 assert (room:forall side j,j<ArithmeticFusedOccurrenceCopyPosition.arity(ArithmeticFusedOccurrenceCopyPosition.Child m side)->derives G(Le(s j)(size B))).
 { intros side0 j h;eapply transitive;[apply rooms;exact(Nat.lt_le_trans _ _ _ h(arity side0))|apply capacity]. }
 assert (cap:derives G(Le(ArithmeticFusedOccurrenceCopyPosition.result(ArithmeticFusedOccurrenceCopyPosition.Child m side)s)(size B))).
 { destruct side.
   - eapply(bound G B(s 0)(s 1)(s 2)(s 3)(second(s 4)(s 6))(next m(s 5))(s 7)(s 9)(s 13)(s 15));first[exact small|exact C|apply rooms;lia].
   - eapply(bound G B(s 0)(s 1)(s 2)(s 3)(first(s 4))(s 5)(s 6)(s 8)(s 12)(s 14));first[exact small|exact C|apply rooms;lia]. }
 apply and_intro;[|exact span];destruct side;
 [exact(ArithmeticFusedOccurrenceCopyPosition.install G(size B)Z(ArithmeticFusedOccurrenceCopyPosition.Child m true)s M(room true)cap(and_left _ _ _ P))|
 exact(ArithmeticFusedOccurrenceCopyPosition.install G(size B)Z(ArithmeticFusedOccurrenceCopyPosition.Child m false)s M(room false)cap(and_left _ _ _ P))].
Qed.
End ArithmeticFusedOccurrenceCopyPositionWalk.
Print Assumptions ArithmeticFusedOccurrenceCopyPositionWalk.root.
Print Assumptions ArithmeticFusedOccurrenceCopyPositionWalk.descend.
