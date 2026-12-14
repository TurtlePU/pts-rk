(** Proof-checking helper for a telescope whose ORIGINAL type formation has
    already been proved. Lambda domains must match the exposed Pi domains
    LITERALLY. The result is an original Typing.typ derivation; no new typing
    relation, formation assumption or unchecked conversion is introduced. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Inversions DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck DirectREval.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
Module SortedLambdaCheck.
Import Core RkCheck RkEval.
Definition leaf_checker := forall n,Ctx nat n->Term nat n->Term nat n->answer unit.
Fixpoint check_with (leaf:leaf_checker) fuel {n}(G:Ctx nat n)(t A:Term nat n){struct t}:answer unit :=
 match t with
 |lam U body=>bind(as_pi fuel A)(fun p=>let(V,B):=p in
   if term_eqb U V then check_with leaf fuel(G & U)body B else Rejected TypeMismatch)
 |_=>leaf n G t A
 end.
Theorem check_with_sound leaf
 (HL:forall n G t A r,@wf nat RankSorts n G -> Typed G A(𝓤 r) -> leaf n G t A=Accepted tt -> Typed G t A)
 fuel {n}(t:Term nat n):
 forall G A r,@wf nat RankSorts n G -> Typed G A(𝓤 r) ->
 check_with leaf fuel G t A=Accepted tt -> Typed G t A.
Proof.
 induction t as[n i|n U IHU B IHB|n i|n U IHU body IHbody|n f IHf u IHu];
 intros G A r WG HA H;cbn[check_with]in H;try(eapply HL;eassumption).
 apply bind_ok in H as[[V B][EP HC]];cbn in HC.
 destruct(term_eqb U V)eqn:EV;[|discriminate HC].
 apply term_eqb_sound in EV;subst V.
 pose proof(as_pi_sound fuel A U B EP)as HR.
 assert(HP:Typed G(Π U B)(𝓤 r))by(eapply subject_reduction';eassumption).
 destruct(Π_inversion RankSorts _ _ _ HP)as[a[b[c[Hrule[HU[HB Heq]]]]]].
 eapply (@tConv n G (lam U body)(Π U B)A r);[apply(tLam HU);eapply IHbody;[eapply wf_cons;eassumption|exact HB|exact HC]
 |exact HA|symmetry;apply reduction_equiv;exact HR].
Qed.
Definition original_leaf fuel : leaf_checker := fun n G t A=>
 bind(infer fuel G t)(fun T=>check_conv fuel T A).
Definition head_leaf fuel : leaf_checker := fun n G t A=>
 bind(HeadConversionCheck.HeadConversionCheck.infer fuel G t)
  (fun T=>HeadConversionCheck.HeadConversionCheck.conversion fuel T A).
Definition check_lambdas fuel {n}(G:Ctx nat n)(t A:Term nat n) := check_with(original_leaf fuel)fuel G t A.
Definition check_head_lambdas fuel {n}(G:Ctx nat n)(t A:Term nat n) := check_with(head_leaf fuel)fuel G t A.
Theorem check_lambdas_sound fuel {n}(t:Term nat n) G A r:
 @wf nat RankSorts n G -> Typed G A(𝓤 r) -> check_lambdas fuel G t A=Accepted tt -> Typed G t A.
Proof.
 apply check_with_sound;intros k D u B b W HB HC.
 apply bind_ok in HC as[T[HI HC]].
 eapply tConv;[eapply infer_sound;eassumption|exact HB|eapply check_conv_sound;exact HC].
Qed.
Theorem check_head_lambdas_sound fuel {n}(t:Term nat n) G A r:
 @wf nat RankSorts n G -> Typed G A(𝓤 r) -> check_head_lambdas fuel G t A=Accepted tt -> Typed G t A.
Proof. apply check_with_sound;intros;eapply HeadConversionCheck.HeadConversionCheck.infer_from_sorted;eassumption. Qed.
End SortedLambdaCheck.
Print Assumptions SortedLambdaCheck.check_lambdas_sound.
Print Assumptions SortedLambdaCheck.check_head_lambdas_sound.
