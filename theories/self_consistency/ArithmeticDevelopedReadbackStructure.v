(** Structural syntax of a developed read. A beta arm at the head of an
    atomic application contradicts the recursively transported operator. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticReadbackNodeCases
 ArithmeticDevelopedReadback ArithmeticDevelopedReadbackRows ArithmeticDevelopedReadbackNodes
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadAppView ArithmeticFusedSymbolicHeadOperations
 ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentTriangleNode ArithmeticSuperdevelopmentBinder
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticArgumentPruning.
Module ArithmeticDevelopedReadbackStructure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticDevelopedReadback.ArithmeticDevelopedReadback
 ArithmeticDevelopedReadbackRows.ArithmeticDevelopedReadbackRows ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation kind:=ArithmeticReadbackNodeCases.normal. Local Abbreviation first:=ArithmeticReadbackNodeCases.first_normal.
Local Abbreviation cert:=ArithmeticReadbackNodeCases.certificate_tag.
Definition actual G p b n t d u:=forall J f y,mv G J f->derives J(step (ren f p)(rn f n)(rn f t)y)->
 derives J(result (ren f p)b(rn f n)y(rn f d)(rn f u)).
Definition any G p b n t d u (M:models G p)(read:derives G(input p b n t d u))(use:actual G p b n t d u):row G p b n t d u.
Proof.
 intros J f y m e;eapply or_elim;[exact e| |].
 - eapply changed;[apply under;pose proof(m _ read) as h;rewrite input_ren in h;exact h|
    eapply move_models;[intros T z;apply under,m;exact z|exact M]|apply here].
 - eapply use;[intros T z;apply under,m;exact z|apply here].
Defined.
Definition leaf G p (variable:bool) n a d u (M:models G p)
 (read:derives G (input p false n (unary (if variable then TVar else TSort) a)d u)):
 row G p false n (unary (if variable then TVar else TSort) a)d u.
Proof.
 apply (any _ _ _ _ _ _ _ M read);intros J f y m dev;rewrite ArithmeticArgumentPruning.unary_rename in dev.
 pose (q:=ren f p);pose (K:=move_models _ _ _ _ m M);pose proof (m _ read) as rd;rewrite input_ren,ArithmeticArgumentPruning.unary_rename in rd.
 eapply (ArithmeticSuperdevelopmentSubstitutionCases.invert J (ArithmeticFusedSymbolicHeadAppView.params q) _ _ _ _
    (and_left _ _ _ (and_right _ _ _ (store K))) dev).
 intros I g h k s _ en et ey data;rewrite result_ren;rewrite ArithmeticArgumentPruning.unary_rename in et.
 destruct k.
 - pose proof(h _ rd) as r;rewrite input_ren,ArithmeticArgumentPruning.unary_rename in r.
   eapply changed;[exact r|exact (move_models _ _ _ _ h K)|];eapply transitivity;[apply symmetry;exact et|exact ey].
 - destruct variable;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et| |exact et];discriminate.
 - destruct variable;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et| |exact et];discriminate.
 - destruct variable;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et| |exact et];discriminate.
 - destruct variable;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et| |exact et];discriminate.
Defined.

Definition retained G p q n a b c d A B x y z (M:models G p)
 (src:derives G(input p (kind q)n (binary(tag q)a b)(binary(cert q)c d)(binary(tag q)A B)))
 (whole:derives G(step p n(binary(tag q)a b)z))(shape:derives G(Eq z (binary(tag q)x y)))
 (left:row G p (first q)n a c A)(right:row G p true (next q n)b d B)
 (lx:derives G(edge p n a x))(ry:derives G(edge p (next q n)b y)):
 derives G(result p (kind q)n z (binary(cert q)c d)(binary(tag q)A B)).
Proof.
 eapply different;[apply eq_reflexivity|apply symmetry;exact shape|apply eq_reflexivity|apply eq_reflexivity|].
 eapply ArithmeticDevelopedReadbackNodes.joined;[exact M|exact src|apply or_right;eapply ArithmeticSuperdevelopmentTriangleNode.output;[exact shape|exact whole]|
 exact (observed _ _ _ _ _ _ _ _ left lx)|exact (observed _ _ _ _ _ _ _ _ right ry)].
Defined.
Definition node G p q n a b c d A B (M:models G p)
 (src:derives G(input p (kind q)n (binary(tag q)a b)(binary(cert q)c d)(binary(tag q)A B)))
 (left:row G p (first q)n a c A)(right:row G p true (next q n)b d B):
 row G p (kind q)n (binary(tag q)a b)(binary(cert q)c d)(binary(tag q)A B).
Proof.
 apply (any _ _ _ _ _ _ _ M src);intros J f z m dev;rewrite !binary_rename;rewrite binary_rename in dev.
 pose (v:=ren f p);pose (K:=move_models _ _ _ _ m M);pose proof (m _ src) as r;rewrite input_ren,!binary_rename in r.
 pose (l:=moved_row _ _ _ _ _ _ _ _ _ m left);pose proof (moved_row _ _ _ _ _ _ _ _ _ m right) as rr;rewrite next_rename in rr.
 destruct q.
 1-2: first [eapply (ArithmeticSuperdevelopmentBinder.actual J false _ _ _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (store K)))dev)|
    eapply (ArithmeticSuperdevelopmentBinder.actual J true _ _ _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (store K)))dev)];
    intros I g h x y eq lx ry; rewrite result_ren,!binary_rename;
    pose proof (h _ r) as r1;rewrite input_ren,!binary_rename in r1;pose proof (h _ dev) as dv;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren,binary_rename in dv;
    eapply retained;[exact (move_models _ _ _ _ h K)|exact r1|exact dv|exact eq|exact (moved_row _ _ _ _ _ _ _ _ _ h l)|
       exact (moved_row _ _ _ _ _ _ _ _ _ h rr)|exact lx|exact ry].
 eapply (ArithmeticFusedSymbolicHeadAppView.eliminate J _ _ _ _ _ _ _ (store K) dev).
 - intros I g h eq;rewrite result_ren,!binary_rename;pose proof(h _ r) as r1;rewrite input_ren,!binary_rename in r1.
   exact (changed _ _ _ _ _ _ _ _ r1 (move_models _ _ _ _ h K) eq).
 - intros I g h x y eq lx ry;rewrite result_ren,!binary_rename;pose proof (h _ r) as r1;rewrite input_ren,!binary_rename in r1;
   pose proof(h _ dev) as dv;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren,binary_rename in dv.
   eapply retained;[exact (move_models _ _ _ _ h K)|exact r1|exact dv|apply symmetry;exact eq|exact (moved_row _ _ _ _ _ _ _ _ _ h l)|
        exact (moved_row _ _ _ _ _ _ _ _ _ h rr)|apply or_right;exact lx|apply or_right;exact ry].
 - intros I g h x y arg lx _ _;apply false_elim.
   eapply ArithmeticDevelopedReadbackNodes.atomic_contradiction;[exact (move_models _ _ _ _ h K)|].
   apply (l I g (binary TLam x y)h),or_right;exact lx.
Defined.
End ArithmeticDevelopedReadbackStructure.
Print Assumptions ArithmeticDevelopedReadbackStructure.node.
