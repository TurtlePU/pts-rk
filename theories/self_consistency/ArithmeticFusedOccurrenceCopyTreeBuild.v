(** Compose two independently produced hereditary certificates in one
    finite least relation. The actual ranked parent bounds all new
    witnesses, including both children and the binder's hidden grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeView
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyStructural ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyTreeBuild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyTreeLive.cap.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyTree.model. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyTree.row.
Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark. Local Abbreviation next:=ArithmeticFusedOccurrenceCopyTreeView.next.
Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local. Local Abbreviation left0:=ArithmeticRankedCompactRows.left_small. Local Abbreviation right0:=ArithmeticRankedCompactRows.right_small.
Definition rooms p n t l:=And(Le n(rank p))(And(Le t(rank p))(Le l(rank p))).
Lemma rooms_ren p n t l f:rename_formula f(rooms p n t l)=rooms(ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold rooms;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma mark_ren b g i l r f:rn f(mark b g i l r)=mark b(rn f g)(rn f i)(rn f l)(rn f r).
Proof. destruct b;unfold mark,ArithmeticRankedRedexProgram.binder_stamp,ArithmeticRankedRedexProgram.app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition bounded_key G p n t l (B:derives G(rooms p n t l)):derives G(Le(ArithmeticFusedOccurrenceCopyTree.key n t l)(ArithmeticFusedOccurrenceCopyTree.size p)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;exact B|apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left|eapply and_right];eapply and_right;exact B]. Defined.
Definition node_in G Q p Z b lam n x y l r g i
: (let t:=binary(tag b lam)x y in let a:=mark b g i l r in
  derives G(model Q p Z)->derives G(rooms p n t a)->derives G(local Q p n t a)->
  derives G(row p Z n x l)->derives G(row p Z(next b n)y r)->derives G(row p Z n t a)).
Proof.
 intros t a M B L X Y;pose (h:=if b then i else Zero);pose (w:=fun z=>nth z [n;t;a;x;y;l;r;g;h] Zero).
 pose (N:=and_left _ _ _ B);pose (T:=and_left _ _ _ (and_right _ _ _ B));pose (A:=and_right _ _ _ (and_right _ _ _ B)).
 eapply (ArithmeticFusedOccurrenceCopyTree.install G Q p Z n t a w);[exact M|exact (bounded_key _ _ _ _ _ B)| |].
 - assert (xx:derives G(Le x(rank p))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact T]).
   assert (yy:derives G(Le y(rank p))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact T]).
   assert (ll:derives G(Le l(rank p))) by (destruct b;eapply transitive;[apply left0|eapply transitive;[apply right0|exact A]|apply left0|eapply transitive;[apply right0|exact A]]).
   assert (rr:derives G(Le r(rank p))) by (destruct b;eapply transitive;[apply right0|eapply transitive;[apply right0|exact A]|apply right0|eapply transitive;[apply right0|exact A]]).
   assert (gg:derives G(Le g(rank p))) by (destruct b;eapply transitive;[apply left0|eapply transitive;[apply left0|exact A]|apply left0|exact A]).
   assert (ii:derives G(Le h(rank p))) by (destruct b;[eapply transitive;[apply right0|eapply transitive;[apply left0|exact A]]|apply zero]).
   intros k I;do 9(destruct k as [|k];[first[exact N|exact T|exact A|exact xx|exact yy|exact ll|exact rr|exact gg|exact ii]|]);lia.
 - apply and_intro;[apply and_intro;[apply eq_reflexivity|exact L]|apply or_right];destruct b;[apply or_right|apply or_left];apply and_intro.
   + apply and_intro;[destruct lam;[apply or_left|apply or_right];apply eq_reflexivity|apply eq_reflexivity].
   + apply and_intro;[exact X|exact Y].
   + apply and_intro;apply eq_reflexivity.
   + apply and_intro;[exact X|exact Y].
Defined.
Theorem node G Q p b lam n x y l r g i
: (let t:=binary(tag b lam)x y in let a:=mark b g i l r in
  derives G(rooms p n t a)->derives G(local Q p n t a)->derives G(good Q p n x l)->derives G(good Q p(next b n)y r)->derives G(good Q p n t a)).
Proof.
 intros t a B L X Y;eapply (ArithmeticFusedOccurrenceCopyTreeLive.fresh G Q p);intros K f Z mv V M.
 pose proof (mv _ B) as bounds;rewrite rooms_ren in bounds;unfold t,a in bounds;rewrite ArithmeticBinaryConstructors.binary_rename,mark_ren in bounds.
 pose proof (mv _ L) as origin;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren in origin;unfold t,a in origin;rewrite ArithmeticBinaryConstructors.binary_rename,mark_ren in origin.
 pose proof (mv _ X) as lt;pose proof (mv _ Y) as rt;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren in lt,rt|-*;unfold t,a;rewrite ArithmeticBinaryConstructors.binary_rename,mark_ren.
 eapply ArithmeticFusedOccurrenceCopyTreeLive.pack;[exact V|exact M|eapply node_in;[exact M|exact bounds|exact origin| |]];eapply ArithmeticFusedOccurrenceCopyTreeLive.in_model;[exact V|exact M|exact lt|exact V|exact M|destruct b;exact rt].
Qed.
Definition leaf_tag (b:bool):=if b then TVar else TSort.
Definition leaf_in G Q p Z v n c l (M:derives G(model Q p Z))(B:derives G(rooms p n (unary(leaf_tag v)c)l)):
 derives G(row p Z n(unary(leaf_tag v)c)l).
Proof.
 pose (t:=unary(leaf_tag v)c);pose (w:=fun z=>nth z [n;t;l;c;Zero;Zero;Zero;Zero;Zero] Zero).
 pose (N:=and_left _ _ _ B);pose (T:=and_left _ _ _ (and_right _ _ _ B));pose (A:=and_right _ _ _ (and_right _ _ _ B)).
 eapply (ArithmeticFusedOccurrenceCopyTree.install G Q p Z n t l w);[exact M|exact (bounded_key _ _ _ _ _ B)| |].
 - assert (C:derives G(Le c(rank p))) by (eapply transitive;[apply right0|exact T]).
   intros k I;do 9(destruct k as [|k];[first[exact N|exact T|exact A|exact C|apply zero]|]);lia.
 - apply and_intro;[apply and_intro;[apply eq_reflexivity|destruct v;apply ArithmeticFusedOccurrenceCopyStructural.no_local;discriminate]|apply or_left;destruct v;[apply or_left|apply or_right];apply eq_reflexivity].
Defined.
Theorem leaf G Q p v n c l (B:derives G(rooms p n (unary(leaf_tag v)c)l)):derives G(good Q p n(unary(leaf_tag v)c)l).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyTreeLive.fresh G Q p);intros K f Z mv V M;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (mv _ B) as bounds;rewrite rooms_ren,ArithmeticArgumentPruning.unary_rename in bounds.
 eapply ArithmeticFusedOccurrenceCopyTreeLive.pack;[exact V|exact M|eapply leaf_in;[exact M|exact bounds]].
Qed.
End ArithmeticFusedOccurrenceCopyTreeBuild.
Print Assumptions ArithmeticFusedOccurrenceCopyTreeBuild.node.
Print Assumptions ArithmeticFusedOccurrenceCopyTreeBuild.leaf.
