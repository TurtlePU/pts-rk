(** Generated native erasure frames. Source annotation and erased argument
    remain explicit opaque indices. They carry raw Gen4, not resource-validity
    proofs. A frame certifies fixed raw certificate endpoints; it is not an
    arbitrary-carrier parser and does not assume output validity. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceOccurrenceRaw ResourceOccurrenceNative.
Import ListNotations.
Module ResourceOccurrenceEraseNative.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module N := ResourceOccurrenceNative.ResourceOccurrenceNative.
Module Raw := ResourceOccurrenceRaw.ResourceOccurrenceRaw.
Definition C := BC.C.
Definition Input k := N.Application(N.Abstraction k)N.Nil.
Definition payloads := [(10,C);(11,C);(12,C)].
Definition guards := [(20,BC.G(NVar 10));(21,BC.G(NVar 11));(22,BC.G(NVar 12))].
Definition input_at := Input(NVar 12).
Definition input := close(NLam 12 C input_at)eq_refl.
Theorem input_typed : Typed ε input(Arrow BC.carrier BC.carrier).
Proof. RkCheck.certify_with 512. Qed.

Definition motive_type := nArrow C(nArrow C(nArrow C(nArrow C(NSort 6)))).
Definition constructor_case := npis(payloads++guards)
 (napps(NVar 30)[NVar 10;NVar 11;input_at;NVar 12]).
Definition Frame ann u i o := npis[(30,motive_type);(31,constructor_case)]
 (napps(NVar 30)[ann;u;i;o]).
Definition indices := [(0,C);(1,C);(2,C);(3,C)].
Definition frame := close(nlams indices(Frame(NVar 0)(NVar 1)(NVar 2)(NVar 3)))eq_refl.
Definition frame_constructor_type := close(npis(payloads++guards)
 (Frame(NVar 10)(NVar 11)input_at(NVar 12)))eq_refl.
Definition frame_constructor := close(nlams(payloads++guards++
 [(30,motive_type);(31,constructor_case)])
 (napps(NVar 31)(map NVar [10;11;12;20;21;22])))eq_refl.
Theorem frame_sorted : Typed ε frame
 (Arrow BC.carrier(Arrow BC.carrier(Arrow BC.carrier(Arrow BC.carrier(𝓤 8))))).
Proof. RkCheck.certify_with 1024. Qed.
Theorem frame_constructor_type_sorted : Typed ε frame_constructor_type(𝓤 8).
Proof. RkCheck.certify_with 1024. Qed.
Theorem frame_constructor_typed : Typed ε frame_constructor frame_constructor_type.
Proof. RkCheck.certify_with 1024. Qed.

Inductive field := annotation_field | erased_field | input_field | output_field.
Definition selected f := match f with
 | annotation_field=>NVar 10 | erased_field=>NVar 11
 | input_field=>input_at | output_field=>NVar 12 end.
Definition selected_index f := match f with
 | annotation_field=>0 | erased_field=>1 | input_field=>2 | output_field=>3 end.
Definition generated f := match f with
 | annotation_field=>BC.use_guard(NVar 20)
 | erased_field=>BC.use_guard(NVar 21)
 | input_field=>N.GApplication(N.Abstraction(NVar 12))N.Nil
   (N.GAbstraction(NVar 12)(BC.use_guard(NVar 22)))N.GNil
 | output_field=>BC.use_guard(NVar 22) end.
Definition generation_type f := close(npis(payloads++guards)(BC.G(selected f)))
 (ltac:(destruct f;reflexivity)).
Definition generation f := close(nlams(payloads++guards++BC.gen_fields)(generated f))
 (ltac:(destruct f;reflexivity)).
Theorem generation_type_sorted f : Typed ε(generation_type f)(𝓤 7).
Proof. destruct f;RkCheck.certify_with 1024. Qed.
Theorem generation_typed f : Typed ε(generation f)(generation_type f).
Proof. destruct f;RkCheck.certify_with 1024. Qed.
Definition endpoints := indices++[(4,Frame(NVar 0)(NVar 1)(NVar 2)(NVar 3))].
Definition frame_generation_type f := close(npis endpoints(BC.G(NVar(selected_index f))))
 (ltac:(destruct f;reflexivity)).
Definition frame_generation f := close(nlams endpoints
 (napps(NVar 4)[nlams indices(BC.G(NVar(selected_index f)));NClosed(generation f)]))
 (ltac:(destruct f;reflexivity)).
Theorem frame_generation_type_sorted f : Typed ε(frame_generation_type f)(𝓤 9).
Proof. destruct f;RkCheck.certify_with 1024. Qed.
Theorem frame_generation_typed f : Typed ε(frame_generation f)(frame_generation_type f).
Proof. destruct f;RkCheck.certify_with 2048. Qed.

(** Data projection uses inhabited exact-rank padding. Only the constructor
    beta theorem below identifies the projections with supplied payloads. *)
Definition extract_type := close(npis endpoints C)eq_refl.
Definition extract f := close(nlams endpoints
 (NApp(napps(NVar 4)[nlams indices N.padded_data;
  nlams(payloads++guards++[(82,NClosed N.unit5)])(selected f)])(NClosed N.star5)))
 (ltac:(destruct f;reflexivity)).
Theorem extract_type_sorted : Typed ε extract_type(𝓤 9).
Proof. RkCheck.certify_with 1024. Qed.
Theorem extract_typed f : Typed ε(extract f)extract_type.
Proof. destruct f;RkCheck.certify_with 2048. Qed.

Definition input_native {n}(k:Term nat n) :=
 N.application_native(N.abstraction_native k)N.nil_native.
Definition frame_native {n}(ann u i o:Term nat n) :=
 app(app(app(app(lift_closed frame)ann)u)i)o.
Definition constructor_native {n}(ann u k ga gu gk:Term nat n) :=
 app(app(app(app(app(app(lift_closed frame_constructor)ann)u)k)ga)gu)gk.
Definition extract_native {n} f(ann u i o w:Term nat n) :=
 app(app(app(app(app(lift_closed(extract f))ann)u)i)o)w.
Definition selected_native {n} f(ann u k:Term nat n) := match f with
 | annotation_field=>ann | erased_field=>u | input_field=>input_native k | output_field=>k end.
Definition v0 : Term nat 6 := var fzero.
Definition v1 : Term nat 6 := var(fsucc fzero).
Definition v2 : Term nat 6 := var(fsucc(fsucc fzero)).
Definition v3 : Term nat 6 := var(fsucc(fsucc(fsucc fzero))).
Definition v4 : Term nat 6 := var(fsucc(fsucc(fsucc(fsucc fzero)))).
Definition v5 : Term nat 6 := var(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))).
Lemma extract_constructor_schema f :
 extract_native f v0 v1(input_native v2)v2(constructor_native v0 v1 v2 v3 v4 v5)
 =ᵝ selected_native f v0 v1 v2.
Proof. destruct f;apply(RkEval.convert_equal_sound 1024);vm_compute;reflexivity. Qed.
Theorem extract_constructor_beta {n} f(ann u k ga gu gk:Term nat n) :
 extract_native f ann u(input_native k)k(constructor_native ann u k ga gu gk)
 =ᵝ selected_native f ann u k.
Proof.
 pose proof(replace_equiv(fin_match ann(fin_match u(fin_match k(fin_match ga
  (fin_match gu(fin_match gk(fun i:Fin 0=>match i with end)))))))
   _ _ (extract_constructor_schema f))as H.
 destruct f;unfold selected_native,extract_native,constructor_native,input_native,
  N.application_native,N.abstraction_native,N.nil_native,BC.PairTerm,
  v0,v1,v2,v3,v4,v5 in *;structural_substitution_in H;exact H.
Qed.
Definition raw_input k := Raw.application(Raw.abstraction k)Raw.nil_code.
Theorem input_quote k : input_native(BC.quote k)=BC.quote(raw_input k).
Proof. reflexivity. Qed.
Definition quote_frame ann u k := constructor_native(BC.quote ann)(BC.quote u)(BC.quote k)
 (BC.generation4 ann)(BC.generation4 u)(BC.generation4 k).
Theorem quote_preserves_erased ann u k :
 extract_native annotation_field(BC.quote ann)(BC.quote u)(BC.quote(raw_input k))
  (BC.quote k)(quote_frame ann u k)=ᵝ BC.quote ann /\
 extract_native erased_field(BC.quote ann)(BC.quote u)(BC.quote(raw_input k))
  (BC.quote k)(quote_frame ann u k)=ᵝ BC.quote u.
Proof.
 split.
 - exact(extract_constructor_beta annotation_field(BC.quote ann)(BC.quote u)(BC.quote k)
   (BC.generation4 ann)(BC.generation4 u)(BC.generation4 k)).
 - exact(extract_constructor_beta erased_field(BC.quote ann)(BC.quote u)(BC.quote k)
   (BC.generation4 ann)(BC.generation4 u)(BC.generation4 k)).
Qed.


(** The same constructor at its displayed frame-family index. Keeping the
    family application explicit avoids expanding the whole frame telescope
    during each later argument substitution. *)
Definition constructor_interface_type := close(npis(payloads++guards)
 (napps(NClosed frame)[NVar 10;NVar 11;input_at;NVar 12]))eq_refl.
Theorem constructor_interface_typed : Typed ε frame_constructor constructor_interface_type.
Proof. RkCheck.certify_with 2048. Qed.
Local Ltac shape_typing :=
 first [assumption|lazymatch goal with
 | |- Typed ε(BC.PairTerm ?x ?y)_ => apply(BC.pair_application x y);shape_typing
 | |- Typed ε(lift_closed(BC.atom ?t))_ => rewrite lift_closed_zero;exact(BC.atom_typed t)
 | |- Typed ε(BC.atom ?t)_ => exact(BC.atom_typed t)
 end].
Local Ltac substitution_goal :=
 unfold subst;
 repeat first[rewrite replace_lift_closed|rewrite replace_shift_substitution
 |rewrite replace_shift|rewrite replace_application|rewrite replace_variable
 |rewrite lift_closed_zero|progress cbn[transpose fin_match eq_rect]];reflexivity.
Local Lemma apply_domain {n}(G:Ctx nat n)(f u A D:Term nat n)(B:Term nat(S n)) :
 Typed G f(Π A B)->Typed G u D->A=D->Typed G(app f u)(subst B u).
Proof. intros Hf Hu <-;exact(tApp Hf Hu). Qed.
Arguments apply_domain {n G f u A D B} _ _ _.
Lemma input_native_typed k : Typed ε k BC.carrier -> Typed ε(input_native k)BC.carrier.
Proof.
 intro H;unfold input_native,N.application_native,N.abstraction_native,N.nil_native;
 shape_typing.
Qed.
Lemma frame_application_sorted ann u i o :
 Typed ε ann BC.carrier -> Typed ε u BC.carrier ->
 Typed ε i BC.carrier -> Typed ε o BC.carrier ->
 Typed ε(frame_native ann u i o)(𝓤 8).
Proof.
 intros Ha Hu Hi Ho;unfold frame_native;rewrite lift_closed_zero.
 eapply arrow_application;[|exact Ho];eapply arrow_application;[|exact Hi];
 eapply arrow_application;[|exact Hu];eapply arrow_application;[exact frame_sorted|exact Ha].
Qed.
Theorem constructor_application ann u k ga gu gk :
 Typed ε ann BC.carrier -> Typed ε u BC.carrier -> Typed ε k BC.carrier ->
 Typed ε ga(app BC.gen ann) -> Typed ε gu(app BC.gen u) -> Typed ε gk(app BC.gen k) ->
 Typed ε(constructor_native ann u k ga gu gk)(frame_native ann u(input_native k)k).
Proof.
 intros Ha Hu Hk Hga Hgu Hgk.
 pose proof(tApp constructor_interface_typed Ha)as H.
 pose proof(tApp H Hu)as J;clear H.
 pose proof(tApp J Hk)as H;clear J.
 unshelve epose proof(apply_domain H Hga _)as J.
 { substitution_goal. } clear H.
 unshelve epose proof(apply_domain J Hgu _)as H.
 { substitution_goal. } clear J.
 unshelve epose proof(apply_domain H Hgk _)as J.
 { substitution_goal. } clear H.
 structural_substitution_in J.
 unfold constructor_native,frame_native;rewrite !lift_closed_zero;exact J.
Qed.
Theorem quote_frame_typed ann u k :
 Typed ε(quote_frame ann u k)
  (frame_native(BC.quote ann)(BC.quote u)(BC.quote(raw_input k))(BC.quote k)).
Proof.
 exact(constructor_application(BC.quote ann)(BC.quote u)(BC.quote k)
  (BC.generation4 ann)(BC.generation4 u)(BC.generation4 k)
  (BC.quote_typed ann)(BC.quote_typed u)(BC.quote_typed k)
  (BC.generation4_typed ann)(BC.generation4_typed u)(BC.generation4_typed k)).
Qed.

(** Every raw input has an outcome, including malformed constructor shapes.
    This external parser is not silently identified with a native C1 destructor. *)
Definition split_input c := match Raw.app_view c with
 | Some(f,Atom GEmpty)=>Raw.abs_view f | _=>None end.
Theorem split_input_exact c k : split_input c=Some k <-> c=raw_input k.
Proof.
 split;[|intros->;reflexivity].
 unfold split_input;destruct(Raw.app_view c)as[[f ds]|]eqn:E;[|discriminate].
 destruct ds as[t|l r];[destruct t;try discriminate|discriminate].
 intro H;apply Raw.abs_view_exact in H;apply Raw.app_view_exact in E;subst;reflexivity.
Qed.
Theorem split_input_failure c : split_input c=None <-> forall k,c<>raw_input k.
Proof.
 split;[intros H k E;subst;discriminate|].
 intro H;destruct(split_input c)as[k|]eqn:E;[|reflexivity].
 apply split_input_exact in E;exfalso;eapply H;exact E.
Qed.
Theorem split_input_total c : split_input c=None \/ exists k,split_input c=Some k.
Proof. destruct(split_input c)as[k|];[right;eauto|left;reflexivity]. Qed.
Theorem split_input_frame ann u c k : split_input c=Some k ->
 Typed ε(quote_frame ann u k)
  (frame_native(BC.quote ann)(BC.quote u)(BC.quote c)(BC.quote k)).
Proof. intro H;apply split_input_exact in H;subst;apply quote_frame_typed. Qed.
End ResourceOccurrenceEraseNative.
Print Assumptions ResourceOccurrenceEraseNative.frame_constructor_typed.
Print Assumptions ResourceOccurrenceEraseNative.generation_typed.
Print Assumptions ResourceOccurrenceEraseNative.frame_generation_typed.
Print Assumptions ResourceOccurrenceEraseNative.extract_typed.
Print Assumptions ResourceOccurrenceEraseNative.extract_constructor_beta.
Print Assumptions ResourceOccurrenceEraseNative.quote_preserves_erased.
Print Assumptions ResourceOccurrenceEraseNative.split_input_exact.
Print Assumptions ResourceOccurrenceEraseNative.split_input_failure.

Print Assumptions ResourceOccurrenceEraseNative.constructor_application.
Print Assumptions ResourceOccurrenceEraseNative.quote_frame_typed.
Print Assumptions ResourceOccurrenceEraseNative.split_input_frame.
