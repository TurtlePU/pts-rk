(** The original firing of (lambda x. x l) has a normal last digit when l
    is a sort or a different variable and the final operand is a normal
    lambda. Its firing-time operand may still reduce. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity ArithmeticRankedSubstitutionVariable ArithmeticOperationLeaves
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticRankOneApplicationCases
 ArithmeticApplicationResidualCases ArithmeticFusedHigherSelectedBody ArithmeticFusedHigherUnitLeaf ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticProjectedRawInput ArithmeticNormalConstructors ArithmeticDomainSyntax.
Module ArithmeticFusedHigherSelectedLeaf.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation leaf v a:=(unary (ArithmeticNormalConstructors.leaf_tag v)a). Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Definition rigid (v:bool) a:=if v then Not (Eq a Zero) else Eq Zero Zero.
Definition zero_code G W R a (m:derives G (model W R (Succ W)))(num:derives G (fact R (Succ W) Natural [a;Zero])):derives G (Eq a Zero).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G W R (Succ W)a Zero m num)|eapply and_left;apply here|].
 apply false_elim;eapply ArithmeticNaturalInjectivity.positive_value_zero;[apply under;exact m|apply here].
Defined.
Definition shape G v p f a x outer name X (pm:derives G (frame p))(rd:derives G (rigid v name))
 (fired:derives G (ArithmeticParallelPassViewSyntax.beta p f a x))(old:derives G (Eq f(lam outer (app (var Zero)(leaf v name)))))
 (use:forall J g j,mv G J g->derives J (Eq (rn g x)(app (rn g a)(leaf v j)))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply ArithmeticFusedHigherSelectedBody.project;[exact pm|exact (ArithmeticFusedHigherSelectedBody.literal G p f a x outer (leaf v name) old fired)|].
 intros J g y move sq raw;pose proof (move _ pm) as mm;rewrite frame_rename in mm.
 rewrite ArithmeticArgumentPruning.unary_rename in raw;destruct v.
 - eapply ArithmeticRankedSubstitutionVariable.view;[exact (and_left _ _ _ mm)|exact raw| |].
   + intros K h j lift eq;rewrite ArithmeticDomainSyntax.rename_formula_comp.
     pose proof (lift _ sq) as sep;cbn [rename_formula] in sep;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in sep.
     eapply (use K (fun i=>h(g i)) j (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift)).
     eapply transitivity;[exact sep|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact eq]].
   + intros K h lift num _;apply false_elim;eapply imp_elim;[exact (lift _ (move _ rd))|].
     pose proof (lift _ (and_left _ _ _ mm)) as mr;rewrite model_rename in mr;eapply zero_code;[exact mr|exact num].
 - eapply (use J g (rn g name) move);eapply transitivity;[exact sq|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|]].
   eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (and_left _ _ _ mm)|exact raw].
Defined.
Theorem captured G v P p q s n r z F V k x f a outer name A b X (mp:derives G (conditions P))(pm:derives G (frame p))(sm:derives G (frame s))
 (run:derives G (cap p q s n r z F V k x f a))(unit:derives G (Eq k (Succ Zero)))(rd:derives G (rigid v name))
 (old:derives G (Eq f(lam outer (app (var Zero)(leaf v name)))))(normal:derives G (nf P n V))(head:derives G (Eq V(lam A b)))(scope:sc G n x)
 (use:forall J g N,mv G J g->derives J (conditions N)->derives J (nf N (rn g n)(rn g z))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply shape;[exact pm|exact rd|exact (and_left _ _ _ (and_right _ _ _ run))|exact old|].
 intros J g j move eq;pose proof (move _ mp) as model;rewrite conditions_rename in model.
 pose proof (move _ pm) as point;rewrite frame_rename in point;pose proof (move _ sm) as arg;rewrite frame_rename in arg.
 pose proof (move _ run) as run0;rewrite ArithmeticRankOneApplicationCases.capture_ren in run0.
 pose proof (move _ normal) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0;pose proof (move _ head) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
 eapply ArithmeticFusedHigherUnitLeaf.captured;[exact model|exact point|exact arg|exact run0|exact (move _ unit)|exact eq|exact nf0|exact hd|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move scope)|].
 intros L h N lift m norm;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !ArithmeticEquality.rename_term_comp in norm.
 eapply (use L (fun i=>h(g i)) N (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));assumption.
Qed.
End ArithmeticFusedHigherSelectedLeaf.
Print Assumptions ArithmeticFusedHigherSelectedLeaf.captured.
