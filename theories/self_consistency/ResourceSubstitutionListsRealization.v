(** Literal list coding and standard inhabitants of plain list concatenation.
    The witness recursively applies the native constructors; no append table
    or output-generation hypothesis is supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceTyping ResourceSubstitutionTransform ResourceSubstitutionLists
  NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceSubstitutionListsRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.

Fixpoint list_code (xs:list code) : code := match xs with
 | []=>Atom GEmpty |x::xs=>Pair(Atom GExtend)(Pair x(list_code xs)) end.
Definition log_code (xs:list(code*code)) :=
  list_code(map(fun p=>Pair(fst p)(snd p))xs).
Lemma list_code_injective xs ys : list_code xs=list_code ys -> xs=ys.
Proof.
 revert ys;induction xs;intros[|y ys]H;cbn[list_code]in H;
 try discriminate;auto. injection H as -> H;f_equal;auto.
Qed.
Lemma read_list_code xs :
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream(list_code xs)=Some xs.
Proof.
 induction xs as[|x xs IH];[reflexivity|].
 change (match ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream(list_code xs)
   with Some ys=>Some(x::ys)|None=>None end=Some(x::xs)).
 now rewrite IH.
Qed.
Lemma read_stream_exact ds xs :
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream ds=Some xs ->
 ds=list_code xs.
Proof.
 revert ds xs;fix IH 1;intros ds xs H;destruct ds as[t|h fields].
 - destruct t;cbn[ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream]in H;
   try discriminate;injection H as <-;reflexivity.
 - destruct h as[t|];try discriminate;destruct t;try discriminate.
   destruct fields as[t|q tail];try discriminate.
   cbn[ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream]in H.
   destruct(ResourceSubstitutionTransform.ResourceSubstitutionTransform.read_stream tail)as[ys|]eqn:E;try discriminate.
   injection H as <-. cbn[list_code];f_equal;f_equal.
   now apply IH in E.
Qed.

Definition At (x y z:closed_term) :=
 NamedBeta.NamedBeta.apply_spine ResourceSubstitutionLists.ResourceSubstitutionLists.append[x;y;z].
Definition ConsTerm (x xs:closed_term) := PairTerm(atom GExtend)(PairTerm x xs).
Definition nil_application y gy := NamedBeta.NamedBeta.apply_spine
 ResourceSubstitutionLists.ResourceSubstitutionLists.nil[y;gy].
Lemma nil_application_typed y gy : Typed ε y carrier ->
 Typed ε gy(app gen y) -> Typed ε(nil_application y gy)(At(atom GEmpty)y y).
Proof.
 intros Hy Hgy;unfold nil_application.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=[(0,ResourceSubstitutionLists.ResourceSubstitutionLists.C);
    (1,ResourceSubstitutionLists.ResourceSubstitutionLists.G(NVar 0))])
  (e:=fun _=>None)(F:=ResourceSubstitutionLists.ResourceSubstitutionLists.nil_type)
  (body:=ResourceSubstitutionLists.ResourceSubstitutionLists.App
    ResourceSubstitutionLists.ResourceSubstitutionLists.Nil(NVar 0)(NVar 0)).
 - repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hy|exact Hgy]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     ResourceSubstitutionLists.ResourceSubstitutionLists.App
     ResourceSubstitutionLists.ResourceSubstitutionLists.Nil napps].
   try rewrite !lift_closed_zero;reflexivity.
 - exact ResourceSubstitutionLists.ResourceSubstitutionLists.nil_typed.
Qed.
Definition cons_application x xs ys zs gx h := NamedBeta.NamedBeta.apply_spine
 ResourceSubstitutionLists.ResourceSubstitutionLists.cons[x;xs;ys;zs;gx;h].
Lemma cons_application_typed x xs ys zs gx h :
 Typed ε x carrier -> Typed ε xs carrier -> Typed ε ys carrier -> Typed ε zs carrier ->
 Typed ε gx(app gen x) -> Typed ε h(At xs ys zs) ->
 Typed ε(cons_application x xs ys zs gx h)(At(ConsTerm x xs)ys(ConsTerm x zs)).
Proof.
 intros Hx Hxs Hys Hz Hgx Hh;unfold cons_application.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=ResourceSubstitutionLists.ResourceSubstitutionLists.cons_args)
  (e:=fun _=>None)(F:=ResourceSubstitutionLists.ResourceSubstitutionLists.cons_type)
  (body:=ResourceSubstitutionLists.ResourceSubstitutionLists.App
   (ResourceSubstitutionLists.ResourceSubstitutionLists.Cons(NVar 30)(NVar 31))
   (NVar 32)(ResourceSubstitutionLists.ResourceSubstitutionLists.Cons(NVar 30)(NVar 33))).
 - unfold ResourceSubstitutionLists.ResourceSubstitutionLists.cons_args,
     ResourceSubstitutionLists.ResourceSubstitutionLists.cons_codes;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hx|exact Hxs|exact Hys|exact Hz|exact Hgx|exact Hh]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
     ResourceSubstitutionLists.ResourceSubstitutionLists.App
     ResourceSubstitutionLists.ResourceSubstitutionLists.Cons
     BranchingCarrier.BranchingCarrier.Node napps].
   try rewrite !lift_closed_zero;reflexivity.
 - exact ResourceSubstitutionLists.ResourceSubstitutionLists.cons_typed.
Qed.
Fixpoint witness (xs ys:list code) : closed_term := match xs with
 | []=>nil_application(quote(list_code ys))(generation4(list_code ys))
 |x::tail=>cons_application(quote x)(quote(list_code tail))(quote(list_code ys))
   (quote(list_code(tail++ys)))(generation4 x)(witness tail ys) end.
Theorem witness_typed xs ys : Typed ε(witness xs ys)
 (At(quote(list_code xs))(quote(list_code ys))(quote(list_code(xs++ys)))).
Proof.
 induction xs as[|x xs IH];cbn[witness list_code List.app quote].
 - apply nil_application_typed;auto using quote_typed,generation4_typed.
 - apply cons_application_typed;auto using quote_typed,generation4_typed.
Qed.
End ResourceSubstitutionListsRealization.
Print Assumptions ResourceSubstitutionListsRealization.witness_typed.
