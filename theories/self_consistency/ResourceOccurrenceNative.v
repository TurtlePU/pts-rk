(** Native, independently indexed duplication frames on the U1-fold carrier.
    The only proof fields are generation of the five opaque payloads. No
    resource-validity or result-typing field occurs in this relation. It is
    a generated view, not a destructor/parser for arbitrary C1 inhabitants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceOccurrenceRaw.
Import ListNotations.

Module ResourceOccurrenceNative.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module Raw := ResourceOccurrenceRaw.ResourceOccurrenceRaw.
Definition C := BC.C.
Definition Node := BC.Node.
Definition Atom t := NClosed (BC.atom t).
Definition Nil := Atom GEmpty.
Definition Cons d ds := Node (Atom GExtend) (Node d ds).
Definition Single d := Cons d Nil.
Definition Two d e := Cons d (Single e).
Definition VarNode A := Node (Atom CVar) A.
Definition Abstraction d := Node (Atom CAbstraction) d.
Definition Application f ds := Node (Atom CApplication) (Node f ds).
Definition Output k d1 d2 := Application (Application k (Single d1)) (Single d2).
Definition Input A B k d1 d2 :=
  Application (Abstraction (Application (Application k (Single (VarNode A)))
    (Single (VarNode B)))) (Two d1 d2).

Definition payloads := [(10,C);(11,C);(12,C);(13,C);(14,C)].
Definition guards := [(20,BC.G(NVar 10));(21,BC.G(NVar 11));
  (22,BC.G(NVar 12));(23,BC.G(NVar 13));(24,BC.G(NVar 14))].
Definition input_at := Input(NVar 10)(NVar 11)(NVar 12)(NVar 13)(NVar 14).
Definition output_at := Output(NVar 12)(NVar 13)(NVar 14).
Definition input := close (nlams payloads input_at) eq_refl.
Definition output := close (nlams payloads output_at) eq_refl.
Definition builder_type := close (npis payloads C) eq_refl.
Theorem builder_type_sorted : Typed ε builder_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem input_typed : Typed ε input builder_type.
Proof. RkCheck.certify_with 512. Qed.
Theorem output_typed : Typed ε output builder_type.
Proof. RkCheck.certify_with 512. Qed.

(** The constructor quantifies over generation outside its motive.
    P has exact result rank 6; the resulting graph fibre has rank 8. *)
Definition motive_type := nArrow C (nArrow C (NSort 6)).
Definition constructor_case := npis (payloads ++ guards)
  (napps(NVar 30)[input_at;output_at]).
Definition Frame i o := npis [(30,motive_type);(31,constructor_case)]
  (napps(NVar 30)[i;o]).
Definition frame := close (nlams [(0,C);(1,C)] (Frame(NVar 0)(NVar 1))) eq_refl.
Definition frame_constructor_type := close (npis (payloads ++ guards)
  (Frame input_at output_at)) eq_refl.
Definition frame_constructor := close (nlams (payloads ++ guards ++
  [(30,motive_type);(31,constructor_case)])
  (napps(NVar 31)(map NVar [10;11;12;13;14;20;21;22;23;24]))) eq_refl.
Theorem frame_sorted : Typed ε frame (Arrow BC.carrier (Arrow BC.carrier (𝓤 8))).
Proof. RkCheck.certify_with 1024. Qed.
Theorem frame_constructor_type_sorted : Typed ε frame_constructor_type (𝓤 8).
Proof. RkCheck.certify_with 1024. Qed.
Theorem frame_constructor_typed : Typed ε frame_constructor frame_constructor_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Fixed constructor trees construct endpoint generation; neither argument
    proof is inspected. These are actual terms using the same Gen4 program. *)
Definition GNode x y gx gy := napps(NVar 205)[x;y;gx;gy].
Definition GAtom t := NVar(300 + BC.IC.tag_number t).
Definition GNil := GAtom GEmpty.
Definition GCons d ds gd gds := GNode(Atom GExtend)(Node d ds)
  (GAtom GExtend)(GNode d ds gd gds).
Definition GSingle d gd := GCons d Nil gd GNil.
Definition GTwo d e gd ge := GCons d (Single e) gd (GSingle e ge).
Definition GVariable A gA := GNode(Atom CVar) A (GAtom CVar) gA.
Definition GAbstraction d gd := GNode(Atom CAbstraction) d (GAtom CAbstraction) gd.
Definition GApplication f ds gf gds := GNode(Atom CApplication)(Node f ds)
  (GAtom CApplication)(GNode f ds gf gds).
Definition GOutput k d1 d2 gk g1 g2 :=
  GApplication (Application k (Single d1)) (Single d2)
    (GApplication k (Single d1) gk (GSingle d1 g1)) (GSingle d2 g2).
Definition GInput A B k d1 d2 gA gB gk g1 g2 :=
  GApplication (Abstraction (Application (Application k (Single(VarNode A)))
      (Single(VarNode B)))) (Two d1 d2)
    (GAbstraction (Application (Application k (Single(VarNode A))) (Single(VarNode B)))
      (GApplication (Application k (Single(VarNode A))) (Single(VarNode B))
        (GApplication k (Single(VarNode A)) gk (GSingle(VarNode A)(GVariable A gA)))
        (GSingle(VarNode B)(GVariable B gB))))
    (GTwo d1 d2 g1 g2).
Definition generation_at (inverse:bool) :=
  if inverse then GInput(NVar 10)(NVar 11)(NVar 12)(NVar 13)(NVar 14)
    (BC.use_guard(NVar 20))(BC.use_guard(NVar 21))(BC.use_guard(NVar 22))
    (BC.use_guard(NVar 23))(BC.use_guard(NVar 24))
  else GOutput(NVar 12)(NVar 13)(NVar 14)(BC.use_guard(NVar 22))
    (BC.use_guard(NVar 23))(BC.use_guard(NVar 24)).
Definition endpoint (inverse:bool) := if inverse then input_at else output_at.
Definition generation_type (inverse:bool) := close (npis(payloads++guards)
  (BC.G(endpoint inverse))) (ltac:(destruct inverse;reflexivity)).
Definition generation (inverse:bool) := close (nlams(payloads++guards++BC.gen_fields)
  (generation_at inverse)) (ltac:(destruct inverse;reflexivity)).
Theorem generation_type_sorted inverse : Typed ε (generation_type inverse) (𝓤 7).
Proof. destruct inverse; RkCheck.certify_with 1024. Qed.
Theorem generation_typed inverse : Typed ε (generation inverse) (generation_type inverse).
Proof. destruct inverse; RkCheck.certify_with 2048. Qed.

Definition endpoints := [(0,C);(1,C);(2,Frame(NVar 0)(NVar 1))].
Definition frame_generation_type (inverse:bool) := close (npis endpoints
  (BC.G(NVar(if inverse then 0 else 1)))) (ltac:(destruct inverse;reflexivity)).
Definition frame_generation (inverse:bool) := close (nlams endpoints
  (napps(NVar 2)[nlams[(40,C);(41,C)](BC.G(NVar(if inverse then 40 else 41)));
    NClosed(generation inverse)])) (ltac:(destruct inverse;reflexivity)).
Theorem frame_generation_type_sorted inverse :
  Typed ε (frame_generation_type inverse) (𝓤 9).
Proof. destruct inverse; RkCheck.certify_with 2048. Qed.
Theorem frame_generation_typed inverse :
  Typed ε (frame_generation inverse) (frame_generation_type inverse).
Proof. destruct inverse; RkCheck.certify_with 2048. Qed.

(** Explicit inhabited padding permits data extraction at the graph's exact
    motive rank. There is no cumulativity or eta rule. *)
Definition unit5 := close (NPi 80(NSort 4)(nArrow(NVar 80)(NVar 80))) eq_refl.
Definition star5 := close (nlams[(80,NSort 4);(81,NVar 80)](NVar 81)) eq_refl.
Definition padded_data := nArrow(NClosed unit5) C.
Inductive field := input_field | output_field | function_field | first_field | second_field.
Definition selected (f:field) := match f with
  | input_field=>input_at | output_field=>output_at | function_field=>NVar 12
  | first_field=>NVar 13 | second_field=>NVar 14 end.
Definition extract_type := close (npis endpoints C) eq_refl.
Definition extract (f:field) := close (nlams endpoints
  (NApp (napps(NVar 2)[nlams[(40,C);(41,C)]padded_data;
    nlams(payloads++guards++[(82,NClosed unit5)])(selected f)])(NClosed star5)))
  (ltac:(destruct f;reflexivity)).
Theorem unit5_sorted : Typed ε unit5 (𝓤 5).
Proof. RkCheck.certify_with 256. Qed.
Theorem star5_typed : Typed ε star5 unit5.
Proof. RkCheck.certify_with 256. Qed.
Theorem extract_type_sorted : Typed ε extract_type (𝓤 9).
Proof. RkCheck.certify_with 1024. Qed.
Theorem extract_typed f : Typed ε (extract f) extract_type.
Proof. destruct f; RkCheck.certify_with 2048. Qed.

(** Literal native endpoints, independent of any resource judgment. *)
Definition nil_native {n} : Term nat n := lift_closed(BC.atom GEmpty).
Definition cons_native {n}(d ds:Term nat n) :=
  BC.PairTerm(lift_closed(BC.atom GExtend))(BC.PairTerm d ds).
Definition single_native {n}(d:Term nat n) := cons_native d nil_native.
Definition two_native {n}(d e:Term nat n) := cons_native d(single_native e).
Definition variable_native {n}(A:Term nat n) := BC.PairTerm(lift_closed(BC.atom CVar))A.
Definition abstraction_native {n}(d:Term nat n) := BC.PairTerm(lift_closed(BC.atom CAbstraction))d.
Definition application_native {n}(f ds:Term nat n) :=
  BC.PairTerm(lift_closed(BC.atom CApplication))(BC.PairTerm f ds).
Definition output_native {n}(k d1 d2:Term nat n) :=
  application_native(application_native k(single_native d1))(single_native d2).
Definition input_native {n}(A B k d1 d2:Term nat n) :=
  application_native(abstraction_native(application_native
    (application_native k(single_native(variable_native A)))
    (single_native(variable_native B))))(two_native d1 d2).
Definition constructor_native {n}(A B k d1 d2 gA gB gk g1 g2:Term nat n) :=
  app(app(app(app(app(app(app(app(app(app(lift_closed frame_constructor)
    A)B)k)d1)d2)gA)gB)gk)g1)g2.
Definition extract_native {n} f (i o w:Term nat n) :=
  app(app(app(lift_closed(extract f))i)o)w.
Definition selected_native {n} f (A B k d1 d2:Term nat n) := match f with
  | input_field=>input_native A B k d1 d2
  | output_field=>output_native k d1 d2
  | function_field=>k | first_field=>d1 | second_field=>d2 end.
Definition v0 : Term nat 10 := var fzero.
Definition v1 : Term nat 10 := var (fsucc fzero).
Definition v2 : Term nat 10 := var (fsucc (fsucc fzero)).
Definition v3 : Term nat 10 := var (fsucc (fsucc (fsucc fzero))).
Definition v4 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc fzero)))).
Definition v5 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Definition v6 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Definition v7 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))).
Definition v8 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))).
Definition v9 : Term nat 10 := var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))).

Lemma extract_constructor_schema f :
  extract_native f (input_native v0 v1 v2 v3 v4) (output_native v2 v3 v4)
    (constructor_native v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) =ᵝ
  selected_native f v0 v1 v2 v3 v4.
Proof. destruct f;apply(RkEval.convert_equal_sound 2048);vm_compute;reflexivity. Qed.

Theorem extract_constructor_beta {n} f (A B k d1 d2 gA gB gk g1 g2:Term nat n) :
  extract_native f (input_native A B k d1 d2) (output_native k d1 d2)
    (constructor_native A B k d1 d2 gA gB gk g1 g2) =ᵝ
  selected_native f A B k d1 d2.
Proof.
  pose proof(replace_equiv
    (fin_match A(fin_match B(fin_match k(fin_match d1(fin_match d2
      (fin_match gA(fin_match gB(fin_match gk(fin_match g1(fin_match g2
        (fun i:Fin 0=>match i with end))))))))))) _ _ (extract_constructor_schema f))as H.
  destruct f;unfold selected_native,extract_native,constructor_native,
    input_native,output_native,application_native,abstraction_native,variable_native,
    two_native,single_native,cons_native,nil_native,BC.PairTerm,
    v0,v1,v2,v3,v4,v5,v6,v7,v8,v9 in *;
    structural_substitution_in H;exact H.
Qed.

Theorem input_quote A B k d1 d2 :
  input_native(BC.quote A)(BC.quote B)(BC.quote k)(BC.quote d1)(BC.quote d2)=
  BC.quote(Raw.input A B k d1 d2).
Proof. reflexivity. Qed.
Theorem output_quote k d1 d2 :
  output_native(BC.quote k)(BC.quote d1)(BC.quote d2)=BC.quote(Raw.output k d1 d2).
Proof. reflexivity. Qed.
Definition quote_frame A B k d1 d2 :=
  constructor_native(BC.quote A)(BC.quote B)(BC.quote k)(BC.quote d1)(BC.quote d2)
    (BC.generation4 A)(BC.generation4 B)(BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2).
Theorem quote_occurrences A B k d1 d2 :
  extract_native first_field (BC.quote(Raw.input A B k d1 d2))
    (BC.quote(Raw.output k d1 d2))(quote_frame A B k d1 d2) =ᵝ BC.quote d1 /\
  extract_native second_field (BC.quote(Raw.input A B k d1 d2))
    (BC.quote(Raw.output k d1 d2))(quote_frame A B k d1 d2) =ᵝ BC.quote d2.
Proof.
  split.
  - exact(extract_constructor_beta first_field (BC.quote A)(BC.quote B)(BC.quote k)
      (BC.quote d1)(BC.quote d2)(BC.generation4 A)(BC.generation4 B)
      (BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2)).
  - exact(extract_constructor_beta second_field (BC.quote A)(BC.quote B)(BC.quote k)
      (BC.quote d1)(BC.quote d2)(BC.generation4 A)(BC.generation4 B)
      (BC.generation4 k)(BC.generation4 d1)(BC.generation4 d2)).
Qed.

End ResourceOccurrenceNative.
Print Assumptions ResourceOccurrenceNative.frame_constructor_typed.
Print Assumptions ResourceOccurrenceNative.generation_typed.
Print Assumptions ResourceOccurrenceNative.frame_generation_typed.
Print Assumptions ResourceOccurrenceNative.extract_typed.

Print Assumptions ResourceOccurrenceNative.extract_constructor_beta.
Print Assumptions ResourceOccurrenceNative.quote_occurrences.
