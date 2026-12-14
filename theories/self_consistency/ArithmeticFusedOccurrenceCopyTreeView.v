(** Invert a certificate at the actual stamped node. Both child
    certificates use the parent's table and the body's physical depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyTree
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyTreeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyTree.row.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyTree.model.
Local Abbreviation point:=ArithmeticFusedOccurrenceCopyTree.point. Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation appmark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation fst0:=ArithmeticPairDeductions.first. Local Abbreviation snd0:=ArithmeticPairDeductions.second.
Definition local_motive Q:=ArithmeticRankedOccurrenceInduction.Motive (fun p _ n t l _ _=>local Q p n t l)
 (fun p d n t l g h=>ltac:(apply bounded_and;[apply ArithmeticFusedOccurrenceCopyOffers.offers_bounded|apply ArithmeticFusedOccurrenceCopyRequests.responds_bounded]))
 (fun p q d n t l g h E=>ArithmeticFusedOccurrenceCopyMotive.local_ext Q p q n t l E)
 (fun p d n t l g h f=>ArithmeticFusedOccurrenceCopyTree.local_ren Q p n t l f)
 (fun p d n t l g h f=>ArithmeticFusedOccurrenceCopyTree.local_sub Q p n t l f).
Definition change G p Z n t l N T L (en:derives G(Eq n N))(et:derives G(Eq t T))(el:derives G(Eq l L))(O:derives G(row p Z n t l)):derives G(row p Z N T L).
Proof.
 assert (e:derives G(Eq(key n t l)(key N T L))) by (apply ArithmeticCallCongruence.pair_equal;[exact en|apply ArithmeticCallCongruence.pair_equal;assumption]).
 apply and_intro;[eapply ArithmeticOrderDeductions.left_equality;[apply successor;exact e|eapply and_left;exact O]|eapply ArithmeticCallCongruence.member_equal;[exact e|eapply and_right;exact O]].
Defined.
Definition origin G Q p Z n t l (M:derives G(model Q p Z))(O:derives G(row p Z n t l)):derives G(local Q p n t l).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyTree.open_row G Q p Z n t l);[exact M|exact O|].
 intros K f s mv data;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in data;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren.
 pose (eq:=and_left _ _ _ (and_left _ _ _ data));pose (end0:=snd0 _ _ _ _ _ eq).
 eapply (ArithmeticUniformSweepInduction.move K (local_motive Q)(ren f p) Zero (s 0)(s 1)(s 2) Zero Zero Zero (rn f n)(rn f t)(rn f l) Zero Zero);
 [apply eq_reflexivity|apply symmetry;eapply fst0;exact eq|apply symmetry;eapply fst0;exact end0|apply symmetry;eapply snd0;exact end0|apply eq_reflexivity|apply eq_reflexivity|eapply and_right;eapply and_left;exact data].
Qed.
Definition tag (bindp lam:bool):=if bindp then (if lam then TLam else TPi) else TApp.
Definition mark (bindp:bool) g i l r:=if bindp then bind g i l r else appmark g l r.
Definition next (bindp:bool)n:=if bindp then Succ n else n.
Definition result p Z bindp n x y l r:=And(row p Z n x l)(row p Z(next bindp n)y r).
Lemma result_ren p Z b n x y l r f:rename_formula f(result p Z b n x y l r)=result (ren f p)(rn f Z)b(rn f n)(rn f x)(rn f y)(rn f l)(rn f r).
Proof. unfold result;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyTree.row_ren;destruct b;reflexivity. Qed.
Definition at_children G p Z bindp lam n x y l r g i (s:fs)
 (en:derives G(Eq n(s 0)))
 (raw:derives G(Eq (binary(tag bindp lam)x y)(binary(tag bindp lam)(s 3)(s 4))))
 (label:derives G(Eq(mark bindp g i l r)(mark bindp(s 7)(s 8)(s 5)(s 6))))
 (D:derives G(result p Z bindp (s 0)(s 3)(s 4)(s 5)(s 6))):derives G(result p Z bindp n x y l r).
Proof.
 pose (r0:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ raw);pose (r1:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 assert (labels:derives G(Eq (ArithmeticTreeCodes.pair_term l r)(ArithmeticTreeCodes.pair_term(s 5)(s 6)))) by (destruct bindp;eapply snd0;exact label).
 apply and_intro.
 - eapply (change G p Z(s 0)(s 3)(s 5)n x l);[apply symmetry;exact en|apply symmetry;exact r0|apply symmetry;eapply fst0;exact labels|eapply and_left;exact D].
 - eapply (change G p Z(next bindp(s 0))(s 4)(s 6)(next bindp n)y r);[apply symmetry;destruct bindp;[apply successor;exact en|exact en]|apply symmetry;exact r1|apply symmetry;eapply snd0;exact labels|eapply and_right;exact D].
Qed.
Theorem children G Q p Z bindp lam n x y l r g i (M:derives G(model Q p Z))
 (O:derives G(row p Z n (binary(tag bindp lam)x y)(mark bindp g i l r))):derives G(result p Z bindp n x y l r).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyTree.open_row G Q p Z n _ _);[exact M|exact O|].
 intros K f s mv data;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename in data;rewrite result_ren.
 assert (em:rn f(mark bindp g i l r)=mark bindp(rn f g)(rn f i)(rn f l)(rn f r)) by (destruct bindp;unfold mark,bind,appmark;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity).
 rewrite em in data;pose (eq:=and_left _ _ _ (and_left _ _ _ data));pose (tail:=snd0 _ _ _ _ _ eq).
 pose (N:=fst0 _ _ _ _ _ eq);pose (T:=fst0 _ _ _ _ _ tail);pose (L:=snd0 _ _ _ _ _ tail).
 pose (parts:=and_right _ _ _ data).
 eapply or_elim;[exact parts| |].
 - eapply or_elim;[apply here| |];apply false_elim;
   match goal with |-derives (?D::?C) _=>pose (impossible:=transitivity _ _ _ _ (under _ _ _ (under _ _ _ T))(here C D)) end;
   destruct bindp,lam.
   all:eapply ArithmeticTreeDeductions.unary_distinct;[|exact impossible];discriminate.
 - eapply or_elim;[apply here| |].
   + match goal with |-derives (?D::?C) _=>pose (obs:=here C D) end.
     pose (ta:=transitivity _ _ _ _ (under _ _ _ (under _ _ _ T))(and_left _ _ _ (and_left _ _ _ obs))).
     pose (la:=transitivity _ _ _ _ (under _ _ _ (under _ _ _ L))(and_right _ _ _ (and_left _ _ _ obs))).
     destruct bindp;[destruct lam;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact ta| |exact ta];discriminate|].
     eapply (at_children _ (ren f p)(rn f Z)false lam _ _ _ _ _ (rn f g)(rn f i)s);[do 2 apply under;exact N|exact ta|exact la|eapply and_right;exact obs].
   + match goal with |-derives (?D::?C) _=>pose (obs:=here C D) end.
     pose (la:=transitivity _ _ _ _ (under _ _ _ (under _ _ _ L))(and_right _ _ _ (and_left _ _ _ obs))).
     eapply or_elim;[eapply and_left;eapply and_left;exact obs| |];
     match goal with |-derives (?D::?C) _=>pose (ta:=transitivity _ _ _ _ (under _ _ _ (under _ _ _ (under _ _ _ T)))(here C D)) end;
     destruct bindp,lam;try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact ta];discriminate].
     all:eapply at_children;[do 3 apply under;exact N|exact ta|apply under;exact la|apply under;eapply and_right;exact obs].
Qed.
End ArithmeticFusedOccurrenceCopyTreeView.
Print Assumptions ArithmeticFusedOccurrenceCopyTreeView.children.
