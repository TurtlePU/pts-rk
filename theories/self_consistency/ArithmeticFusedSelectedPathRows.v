(** Original typing pays for the local environment and cutoff of a source
    path. The recorded paired copy pays for the actual term and stamp.
    All binder and application edges fit in one fixed finite path table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedContext
 ArithmeticFusedSelectedPath ArithmeticRankedRedexProgram ArithmeticSelectedStampViews.
Module ArithmeticFusedSelectedPathRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedPath.ArithmeticFusedSelectedPath.
Local Abbreviation fs:=(nat->term). Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation pos:=ArithmeticFusedSelectedContext.position.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation app:=(binary TApp). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation xt:=(binary GExtend).
Definition room V E k t l:=And(Le E V)(And(Le k V)(And(Le t V)(Le l V))).
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Theorem from_position G X P w N E k n x t l u b T (H:derives G(pos X P w N E k n x t l u b))(ty:derives G(ArithmeticTypedEnvironmentSyntax.typing(obs X)N E t T)):
 derives G(room(width X w)E k t l).
Proof.
 pose(R:=and_right _ _ _ (and_right _ _ _ H)).
 pose(v:=and_left _ _ _ R);pose(z:=and_right _ _ _ R).
 pose (joint:=Add(w 8)(w 10)).
 assert(B:derives G(Le joint(width X w))) by(eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 assert(TN:derives G(Le (ArithmeticHereditaryNormalSetup.normal_bound(obs X))(width X w))) by
 (eapply transitive;[|apply ArithmeticFusedSelectedQueryCopy.includes_source];eapply ArithmeticRankStampNodes.capacity,ArithmeticRankStampNodes.width_le,reflexive).
 apply and_intro;[eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ty)|exact TN]|apply and_intro].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 0 v)|
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]].
 - apply and_intro;[eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 2 v)|
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]]|
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 z)|
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]]].
Qed.
Definition inc G V:derives G(Le V(capacity V)).
Proof. exact(ArithmeticCallBounds.call_field G Context [V;V;V;V;V;V;V]0). Qed.
Definition key_room G V D t l E k x a (R:derives G(room V D Zero t l))(C:derives G(room V E k x a)):
 derives G(Le(key D t l E k x a)(capacity V)).
Proof. unfold key,capacity,args;repeat first[solve[field R]|solve[field C]|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Definition root G Z V D t l (F:derives G(model(capacity V)Z))(R:derives G(room V D Zero t l)):
 derives G(reached Z(capacity V)D t l D Zero t l).
Proof.
 pose(s:=fun i=>nth i [D;t;l]Zero);eapply (install G(capacity V)Z Root s F);[|exact(key_room _ _ _ _ _ _ _ _ _ R R)|exact tt].
 intros h H;change(h<3)in H;destruct h as [|[|[|h]]];try lia.
 all:eapply transitive;[field R|apply inc].
Qed.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Definition kids G V (bit:bool) g i l r (M:derives G(Le (if bit then bind g i l r else stamp g l r)V)):
 derives G(And(Le g V)(And(Le l V)(Le r V))).
Proof.
 destruct bit.
 all:assert(cr:derives G(Le(pair l r)V))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact M]).
 all:apply and_intro;[|apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact cr]|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact cr]]].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact M]].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact M].
Qed.
Definition fields D t l E k x y a b g i:fs:=fun j=>nth j [D;t;l;E;k;x;y;a;b;g;i]Zero.
Definition descend G V Z D t l E k x y a b g i (bit side lam:bool)
 (F:derives G(model(capacity V)Z))(R:derives G(room V D Zero t l))
 (T:derives G(room V E k (if bit then binary(tag lam)x y else app x y)(if bit then bind g i a b else stamp g a b)))
 (prior:derives G(reached Z(capacity V)D t l E k (if bit then binary(tag lam)x y else app x y)(if bit then bind g i a b else stamp g a b)))
 (body:if andb bit side then derives G(room V(xt E x)(Succ k)y b) else unit):
 derives G(reached Z(capacity V)D t l (if andb bit side then xt E x else E)(if andb bit side then Succ k else k)
 (if side then y else x)(if side then b else a)).
Proof.
 pose (s:=fields D t l E k x y a b g i);pose (mark:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ T))).
 pose (terms:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ T))).
 pose (m:=kids G V bit g i a b mark).
 assert (xy:derives G(And(Le x V)(Le y V)))by
 (destruct bit;apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact terms]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact terms]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact terms]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact terms]]).
 assert (bnd:if bit then derives G(Le i V) else unit).
 { destruct bit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact mark]]|exact tt]. }
 destruct bit,side;cbn [andb]in *.
 all:match goal with |-derives _ (reached _ _ _ _ _ ?EE ?kk ?u ?v)=>
 assert(new:derives G(room V EE kk u v))by(first[exact body|repeat first[solve[field xy]|solve[field m]|solve[field T]|apply and_intro]])end.
 all:first[eapply(install G(capacity V)Z(Binder lam true)s F);[|exact(key_room _ _ _ _ _ _ _ _ _ R new)|exact prior]|
 eapply(install G(capacity V)Z(Binder lam false)s F);[|exact(key_room _ _ _ _ _ _ _ _ _ R new)|exact prior]|
 eapply(install G(capacity V)Z(Application true)s F);[|exact(key_room _ _ _ _ _ _ _ _ _ R new)|exact prior]|
 eapply(install G(capacity V)Z(Application false)s F);[|exact(key_room _ _ _ _ _ _ _ _ _ R new)|exact prior]].
 all:intros h H;unfold arity in H;destruct lam;cbn in H.
 all:eapply transitive;[|apply inc];unfold s,fields;do 11 (destruct h as [|h];[first[solve[field R]|solve[field T]|solve[field xy]|solve[field m]|exact bnd|cbn in H;lia]|]);cbn in H;lia.
Qed.
End ArithmeticFusedSelectedPathRows.
Print Assumptions ArithmeticFusedSelectedPathRows.from_position.
Print Assumptions ArithmeticFusedSelectedPathRows.descend.
