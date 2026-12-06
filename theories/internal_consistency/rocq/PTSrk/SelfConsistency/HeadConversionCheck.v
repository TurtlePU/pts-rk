(** Bounded head conversion for proof checking. Literal equality is tested at
    every subtree before further reduction. Accepted comparisons imply the
    ORIGINAL annotated beta relation; failure/exhaustion makes no claim. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation DefEq AbstractRewriting Reduction.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck DirectREval.
Module HeadConversionCheck.
Import Core RkCheck RkEval.
Unset Implicit Arguments.
Definition compare_heads (recur:forall n m,Term nat n->Term nat m->bool)
 {n m}(t:Term nat n)(u:Term nat m):bool :=
 match t,u with
 |𝓤 i,𝓤 j=>Nat.eqb i j
 |var i,var j=>fin_eqb i j
 |Π A B,Π C D=>recur _ _ A C && recur _ _ B D
 |lam A b,lam C d=>recur _ _ A C && recur _ _ b d
 |app f a,app g b=>recur _ _ f g && recur _ _ a b
 |_,_=>false
 end.
Lemma compare_heads_sound (recur:forall n m,Term nat n->Term nat m->bool)
 (Hrecur:forall n(t u:Term nat n),recur n n t u=true->t=ᵝ u)
 n(t u:Term nat n):compare_heads recur t u=true->t=ᵝ u.
Proof.
 destruct t;dependent elimination u;cbn[compare_heads];intro H;try discriminate.
 - apply Nat.eqb_eq in H;subst;reflexivity.
 - apply andb_true_iff in H as[HA HB];apply beta_pi;apply Hrecur;assumption.
 - apply fin_eqb_sound in H;subst;reflexivity.
 - apply andb_true_iff in H as[HA HB];apply beta_lam;apply Hrecur;assumption.
 - apply andb_true_iff in H as[HA HB];apply beta_app;apply Hrecur;assumption.
Qed.
Fixpoint compare (fuel:nat){n m}(t:Term nat n)(u:Term nat m):bool :=
 if term_eqb t u then true else
 match fuel with
 |0=>false
 |S f=>match whnf f t,whnf f u with
   |Finished t',Finished u'=>compare_heads(@compare f)t' u'
   |_,_=>false
   end
 end.
Theorem compare_sound fuel n(t u:Term nat n):compare fuel t u=true->t=ᵝ u.
Proof.
 revert n t u;induction fuel as[|f IH];intros n t u;cbn[compare];
 destruct(term_eqb t u)eqn:E;try(intros _;apply term_eqb_sound in E;subst;reflexivity);
 [discriminate|].
 destruct(whnf f t)as[t'|t']eqn:ET;[|discriminate].
 destruct(whnf f u)as[u'|u']eqn:EU;[|discriminate].
 intro H;apply compare_heads_sound in H;[|exact IH].
 eapply beta_trans;[apply reduction_equiv;eapply whnf_sound;exact ET|].
 eapply beta_trans;[exact H|symmetry;apply reduction_equiv;eapply whnf_sound;exact EU].
Qed.
Definition conversion {n} fuel(A B:Term nat n):answer unit :=
 if compare fuel A B then Accepted tt else Undecided.
Lemma conversion_sound {n}fuel(A B:Term nat n):
 conversion fuel A B=Accepted tt -> A=ᵝ B.
Proof. unfold conversion;destruct(compare fuel A B)eqn:H;[intros _;eapply compare_sound;exact H|discriminate]. Qed.
Fixpoint infer (fuel:nat){n}(G:Ctx nat n)(t:Term nat n){struct t}:answer(Term nat n) :=
 match t with
 |𝓤 r=>Accepted(𝓤 0)
 |var i=>Accepted(G!!i)
 |Π A B=>bind(infer fuel G A)(fun TA=>bind(as_sort fuel TA)(fun a=>
   bind(infer fuel(G & A)B)(fun TB=>bind(as_sort fuel TB)(fun b=>Accepted(𝓤(Nat.max(S a)b))))))
 |lam A b=>bind(infer fuel G A)(fun TA=>bind(as_sort fuel TA)(fun _=>
   bind(infer fuel(G & A)b)(fun B=>Accepted(Π A B))))
 |app f u=>bind(infer fuel G f)(fun F=>bind(as_pi fuel F)(fun AB=>let '(A,B):=AB in
   bind(infer fuel G u)(fun U=>bind(conversion fuel U A)(fun _=>Accepted(subst B u)))))
 end.
Theorem infer_sound fuel {n}(t:Term nat n):forall(G:Ctx nat n)A,
 @wf nat RankSorts n G -> infer fuel G t=Accepted A -> Typed G t A.
Proof.
 induction t as[n r|n A IHA B IHB|n i|n A IHA b IHb|n f IHf u IHu];
 intros G T W H;cbn[infer]in H.
 - inversion H;subst;apply tU.
 - apply bind_ok in H as[TA[EA H]]. apply bind_ok in H as[a[ESa H]].
   apply bind_ok in H as[TB[EB H]]. apply bind_ok in H as[b[ESb H]].
   inversion H;subst T.
   assert(HA:Typed G A(𝓤 a))by(eapply cast_sort;[eapply IHA;eassumption|exact ESa]).
   apply(tPi HA);eapply cast_sort;[eapply IHB;[eapply wf_cons;eassumption|exact EB]|exact ESb].
 - inversion H;subst;apply tV.
 - apply bind_ok in H as[TA[EA H]]. apply bind_ok in H as[a[ES H]].
   apply bind_ok in H as[B[EB H]]. inversion H;subst T.
   assert(HA:Typed G A(𝓤 a))by(eapply cast_sort;[eapply IHA;eassumption|exact ES]).
   apply(tLam HA);eapply IHb;[eapply wf_cons;eassumption|exact EB].
 - apply bind_ok in H as[F[EF H]]. apply bind_ok in H as[[A B][EP H]];cbn in H.
   apply bind_ok in H as[U[EU H]]. apply bind_ok in H as[v[EC H]];destruct v.
   inversion H;subst T.
   assert(HF:Typed G f F)by(eapply IHf;eassumption).
   assert(HU:Typed G u U)by(eapply IHu;eassumption).
   assert(HR:F↠ᵝ Π A B)by(eapply as_pi_sound;exact EP).
   destruct(expose_product G f F A B W HF HR)as[HP[a HA]].
   apply(tApp HP);eapply tConv;[exact HU|exact HA|eapply conversion_sound;exact EC].
Qed.
Theorem infer_from_sorted fuel {n}(G:Ctx nat n)t A r:
 @wf nat RankSorts n G -> Typed G A(𝓤 r) ->
 bind(infer fuel G t)(fun T=>conversion fuel T A)=Accepted tt -> Typed G t A.
Proof.
 intros W HA HC;apply bind_ok in HC as[T[HI HC]].
 eapply tConv;[eapply infer_sound;eassumption|exact HA|eapply conversion_sound;exact HC].
Qed.
End HeadConversionCheck.
Print Assumptions HeadConversionCheck.compare_sound.
Print Assumptions HeadConversionCheck.infer_sound.
