(** External resource-certificate preservation along weak-head reduction.
    Only root beta and reduction in function position are allowed. Lambda
    annotations and argument terms remain literal original syntax. This is
    not a normalization theorem, an original-PTS typing theorem, or a native
    PTS program. It does not assert preservation under enclosing binders. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction AbstractRewriting.
From PTSrk.SelfConsistency Require Import ResourceTyping ResourceSubstitutionGeneral.
Import ListNotations.

Module ResourceSubstitutionHeadReduction.
Import ResourceTyping.ResourceTyping.

Inductive HeadStep (n:nat) : Term nat n -> Term nat n -> Prop :=
| head_beta (annotation:Term nat n) (body:Term nat(S n)) (u:Term nat n) :
    HeadStep n (app(lam annotation body)u) (subst body u)
| head_function (f g u:Term nat n) :
    HeadStep n f g -> HeadStep n (app f u) (app g u).

Definition HeadSteps n := RTC(HeadStep n).

Theorem head_step_original n M N : HeadStep n M N -> M →ᵝ N.
Proof. intro H;induction H;[apply step_beta|now apply step_app_left]. Qed.

Theorem head_steps_original n M N : HeadSteps n M N -> M ↠ᵝ N.
Proof.
 intro H;induction H.
 - apply rtc_refl.
 - eapply rtc_step;[apply head_step_original;exact H|exact IHRTC].
Qed.

(** The function-position case retains the original argument-certificate
    list verbatim. Its ordered resource entries are appended to both sides
    of the function's proved context permutation. *)
Theorem accepted_step selected n M N :
 HeadStep n M N -> forall input K A,
 infer selected M input=Some(K,A) ->
 exists H output,infer selected N output=Some(H,A) /\ Permutation H K.
Proof.
 intro Hstep;induction Hstep as[annotation body u|f g u Hstep IH];
 intros input K A H.
 - eapply ResourceSubstitutionGeneral.ResourceSubstitutionGeneral.accepted_beta;
   exact H.
 - destruct input as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|df ds];[discriminate|].
   cbn[infer]in H.
   destruct(infer selected f df)as[[G T]|]eqn:Hf;[|discriminate].
   destruct T as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|As B];[discriminate|].
   change(match infer_args selected u As ds with
     Some D=>Some(G++D,B)|None=>None end=Some(K,A))in H.
   destruct(infer_args selected u As ds)as[D|]eqn:HD;[|discriminate].
   inversion H;subst K A.
   destruct(IH df G (arrow As B) Hf)as[G'[df'[Hf' HP]]].
   exists(G'++D),(rapp df' ds);split.
   + rewrite(infer_application selected n g u df' ds G' As B Hf'),HD.
     reflexivity.
   + now apply Permutation_app_tail.
Qed.

(** Each constructed certificate is fed into the next step. No target
    certificate or target acceptance is a premise of the path theorem. *)
Theorem accepted_steps selected n M N :
 HeadSteps n M N -> forall input K A,
 infer selected M input=Some(K,A) ->
 exists H output,infer selected N output=Some(H,A) /\ Permutation H K.
Proof.
 intro Hpath;induction Hpath;intros input K A Hinput.
 - exists K,input;split;[exact Hinput|apply Permutation_refl].
 - destruct(accepted_step selected n x y H input K A Hinput)
     as[D[mid[Hmid HD]]].
   destruct(IHHpath mid D A Hmid)as[E[output[Houtput HE]]].
   exists E,output;split;[exact Houtput|].
   eapply Permutation_trans;[exact HE|exact HD].
Qed.

Corollary accepted_steps_empty selected n M N input A :
 HeadSteps n M N -> infer selected M input=Some([],A) ->
 exists output,infer selected N output=Some([],A).
Proof.
 intros Hp Hi;destruct(accepted_steps selected n M N Hp input [] A Hi)
   as[H[output[Ho HP]]].
 apply Permutation_sym in HP;apply Permutation_nil in HP;subst H.
 now exists output.
Qed.

Corollary accepted_step_empty selected n M N input A :
 HeadStep n M N -> infer selected M input=Some([],A) ->
 exists output,infer selected N output=Some([],A).
Proof.
 intros Hs Hi;eapply accepted_steps_empty;[|exact Hi].
 eapply rtc_step;[exact Hs|apply rtc_refl].
Qed.

End ResourceSubstitutionHeadReduction.
Print Assumptions ResourceSubstitutionHeadReduction.head_step_original.
Print Assumptions ResourceSubstitutionHeadReduction.head_steps_original.
Print Assumptions ResourceSubstitutionHeadReduction.accepted_step.
Print Assumptions ResourceSubstitutionHeadReduction.accepted_steps.
Print Assumptions ResourceSubstitutionHeadReduction.accepted_steps_empty.
Print Assumptions ResourceSubstitutionHeadReduction.accepted_step_empty.
