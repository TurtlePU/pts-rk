(** Computed certificate transport along supplied finite weak-head schedules.
    Each schedule entry specifies a depth in the function spine. Source
    reduction is independent of certificate checking. There is no termination
    claim, reduction beneath lambdas, or native PTS program in this module. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceSubstitutionComputedBeta ResourceSubstitutionHeadReduction.
Import ListNotations.

Module ResourceSubstitutionComputedHead.
Import ResourceTyping.ResourceTyping
  ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta
  ResourceSubstitutionHeadReduction.ResourceSubstitutionHeadReduction.

Fixpoint source_step {n}(depth:nat)(M:Term nat n) : option(Term nat n) :=
  match depth with
  | 0 => match M with app(lam ann body)u=>Some(subst body u)|_=>None end
  | S k => match M with
      | app f u=>option_map(fun g=>app g u)(source_step k f)
      | _=>None end
  end.
Fixpoint proof_step {n}(depth:nat)(M:Term nat n)(input:code) : option code :=
  match depth with
  | 0 => match M with
      | app(lam ann body)u=>match contract_beta body input with
          | Rewritten output _=>Some output | _=>None end
      | _=>None end
  | S k => match M,input with
      | app f u,Pair(Atom CApplication)(Pair df ds)=>
          option_map(fun output=>rapp output ds)(proof_step k f df)
      | _,_=>None end
  end.
Fixpoint source_run {n}(schedule:list nat)(M:Term nat n) : option(Term nat n) :=
  match schedule with
  | []=>Some M
  | depth::tail=>match source_step depth M with
      |Some N=>source_run tail N |None=>None end
  end.
Fixpoint run {n}(schedule:list nat)(M:Term nat n)(input:code)
  : option(Term nat n*code) :=
  match schedule with
  | []=>Some(M,input)
  | depth::tail=>match source_step depth M,proof_step depth M input with
      |Some N,Some output=>run tail N output |_,_=>None end
  end.

Lemma source_step_sound depth : forall n(M N:Term nat n),
  source_step depth M=Some N -> HeadStep n M N.
Proof.
  induction depth as[|depth IH];intros n M N H.
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    destruct f as[r|D B|i|ann body|f v];try discriminate.
    inversion H;subst N;constructor.
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    cbn[source_step]in H;destruct(source_step depth f)as[g|]eqn:Hg;
      [|discriminate].
    inversion H;subst N;constructor;eapply IH;exact Hg.
Qed.
Lemma source_step_complete n(M N:Term nat n) :
  HeadStep n M N -> exists depth,source_step depth M=Some N.
Proof.
  intro H;induction H as[ann body u|f g u H IH].
  - exists 0;reflexivity.
  - destruct IH as[depth Hd];exists(S depth);cbn[source_step];now rewrite Hd.
Qed.
Lemma source_run_sound schedule : forall n(M N:Term nat n),
  source_run schedule M=Some N -> HeadSteps n M N.
Proof.
  induction schedule as[|depth tail IH];intros n M N H.
  - inversion H;subst;apply rtc_refl.
  - cbn[source_run]in H;destruct(source_step depth M)as[P|]eqn:HP;
      [|discriminate].
    eapply rtc_step;[eapply source_step_sound;exact HP|eapply IH;exact H].
Qed.
Lemma source_run_complete n(M N:Term nat n) :
  HeadSteps n M N -> exists schedule,source_run schedule M=Some N.
Proof.
  intro H;induction H.
  - exists [];reflexivity.
  - destruct(source_step_complete _ _ _ H)as[depth Hd].
    destruct IHRTC as[schedule Hs];exists(depth::schedule).
    cbn[source_run];now rewrite Hd.
Qed.

(** Success is derived from source acceptance and a source-only step. The
    result is the literal proof_step output, with the argument list retained. *)
Theorem step_preserves selected depth : forall n(M N:Term nat n)input K A,
  source_step depth M=Some N -> infer selected M input=Some(K,A) ->
  exists output H,proof_step depth M input=Some output /\
    infer selected N output=Some(H,A) /\ Permutation H K.
Proof.
  induction depth as[|depth IH];intros n M N input K A HS HI.
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    destruct f as[r|D B|i|ann body|f v];try discriminate.
    inversion HS;subst N.
    destruct(accepted_contract_beta selected n ann body u input K A HI)
      as[output[used[H[HC[HO HP]]]]].
    exists output,H;split;[cbn[proof_step];now rewrite HC|auto].
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    cbn[source_step]in HS;destruct(source_step depth f)as[g|]eqn:Hg;
      [|discriminate].
    inversion HS;subst N.
    destruct input as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|df ds];[discriminate|].
    cbn[infer]in HI.
    destruct(infer selected f df)as[[G T]|]eqn:Hf;[|discriminate].
    destruct T as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|As B];[discriminate|].
    change(match infer_args selected u As ds with
      Some D=>Some(G++D,B)|None=>None end=Some(K,A))in HI.
    destruct(infer_args selected u As ds)as[D|]eqn:HD;[|discriminate].
    inversion HI;subst K A.
    destruct(IH n f g df G(arrow As B)Hg Hf)as[output[H[HC[HO HP]]]].
    exists(rapp output ds),(H++D);split.
    + cbn[proof_step];now rewrite HC.
    + split.
      * rewrite(infer_application selected n g u output ds H As B HO),HD;
          reflexivity.
      * now apply Permutation_app_tail.
Qed.

Theorem run_preserves selected schedule : forall n(M N:Term nat n)input K A,
  source_run schedule M=Some N -> infer selected M input=Some(K,A) ->
  exists output H,run schedule M input=Some(N,output) /\
    infer selected N output=Some(H,A) /\ Permutation H K.
Proof.
  induction schedule as[|depth tail IH];intros n M N input K A HS HI.
  - inversion HS;subst N;exists input,K;repeat split;auto;apply Permutation_refl.
  - cbn[source_run]in HS;destruct(source_step depth M)as[P|]eqn:HP;
      [|discriminate].
    destruct(step_preserves selected depth n M P input K A HP HI)
      as[mid[D[HM[HD HK]]]].
    destruct(IH n P N mid D A HS HD)as[output[H[HR[HO HG]]]].
    exists output,H;split;[cbn[run];now rewrite HP,HM|].
    split;[exact HO|eapply Permutation_trans;[exact HG|exact HK]].
Qed.
Corollary accepted_path selected n(M N:Term nat n)input K A :
  HeadSteps n M N -> infer selected M input=Some(K,A) ->
  exists schedule output H,source_run schedule M=Some N /\
    run schedule M input=Some(N,output) /\
    infer selected N output=Some(H,A) /\ Permutation H K.
Proof.
  intros HS HI;destruct(source_run_complete n M N HS)as[schedule Hs].
  destruct(run_preserves selected schedule n M N input K A Hs HI)
    as[output[H[HR[HO HP]]]].
  exists schedule,output,H;auto.
Qed.
Corollary run_preserves_empty selected schedule n(M N:Term nat n)input A :
  source_run schedule M=Some N -> infer selected M input=Some([],A) ->
  exists output,run schedule M input=Some(N,output) /\
    infer selected N output=Some([],A).
Proof.
  intros HS HI;destruct(run_preserves selected schedule n M N input [] A HS HI)
    as[output[H[HR[HO HP]]]].
  apply Permutation_sym in HP;apply Permutation_nil in HP;subst H;now exists output.
Qed.

(** The first computed step exposes a new root redex; the second consumes the
    certificate actually produced by the first, retaining the outer argument. *)
Definition reentry_source : Term nat 0 :=
  app(app(lam(𝓤 0)(var fzero))(lam(𝓤 0)(var fzero)))(𝓤 0).
Definition reentry_input :=
  rapp(rapp(rabs(rvar unary_function))(one(rabs(rvar ground))))(one rconst).
Theorem computed_reentry :
  infer 0 reentry_source reentry_input=Some([],ground) /\
  proof_step 1 reentry_source reentry_input=
    Some(rapp(rabs(rvar ground))(one rconst)) /\
  source_run [1;0] reentry_source=Some(𝓤 0) /\
  run [1;0] reentry_source reentry_input=Some(𝓤 0,rconst).
Proof. repeat split;reflexivity. Qed.
Theorem no_step_is_explicit :
  source_run [0] (@𝓤 nat 0 0)=None /\ run [0] (@𝓤 nat 0 0)rconst=None.
Proof. split;reflexivity. Qed.

Print Assumptions source_step_sound.
Print Assumptions source_run_complete.
Print Assumptions step_preserves.
Print Assumptions run_preserves.
Print Assumptions accepted_path.
Print Assumptions run_preserves_empty.
Print Assumptions computed_reentry.
End ResourceSubstitutionComputedHead.
