(** Plain C1 list concatenation for proof streams and ordered use logs.
    Elements are arbitrary generated codes, not numeric context declarations.
    No output-generation or semantic-checking premise occurs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier.
Import ListNotations.
Module ResourceSubstitutionLists.
Import CommonCodes Core Structural.

Definition C := BranchingCarrier.BranchingCarrier.C.
Definition Nil := NClosed(BranchingCarrier.BranchingCarrier.atom GEmpty).
Definition Cons x xs := BranchingCarrier.BranchingCarrier.Node
  (NClosed(BranchingCarrier.BranchingCarrier.atom GExtend))
  (BranchingCarrier.BranchingCarrier.Node x xs).
Definition G := BranchingCarrier.BranchingCarrier.G.
Definition AR x y z := napps(NVar 20)[x;y;z].
Definition nil_args := [(30,C);(31,G(NVar 30))].
Definition cons_codes := [(30,C);(31,C);(32,C);(33,C)].
Definition cons_method_args := cons_codes++[(34,G(NVar 30));
  (35,AR(NVar 31)(NVar 32)(NVar 33))].
Definition fields := [(20,nArrow C(nArrow C(nArrow C(NSort 6))));
  (21,npis nil_args(AR Nil(NVar 30)(NVar 30)));
  (22,npis cons_method_args
    (AR(Cons(NVar 30)(NVar 31))(NVar 32)(Cons(NVar 30)(NVar 33))))].
Definition append := close(nlams[(0,C);(1,C);(2,C)]
  (npis fields(AR(NVar 0)(NVar 1)(NVar 2))))eq_refl.
Definition App x y z := napps(NClosed append)[x;y;z].
Definition nil_type := close(npis[(0,C);(1,G(NVar 0))]
  (App Nil(NVar 0)(NVar 0)))eq_refl.
Definition nil := close(nlams([(0,C);(1,G(NVar 0))]++fields)
  (napps(NVar 21)[NVar 0;NVar 1]))eq_refl.
Definition cons_args := cons_codes++[(34,G(NVar 30));
  (35,App(NVar 31)(NVar 32)(NVar 33))].
Definition cons_type := close(npis cons_args
  (App(Cons(NVar 30)(NVar 31))(NVar 32)(Cons(NVar 30)(NVar 33))))eq_refl.
Definition cons := close(nlams(cons_args++fields)
  (napps(NVar 22)[NVar 30;NVar 31;NVar 32;NVar 33;NVar 34;
    napps(NVar 35)[NVar 20;NVar 21;NVar 22]]))eq_refl.
Theorem append_sorted : Typed ε append
  (Arrow BranchingCarrier.BranchingCarrier.carrier
    (Arrow BranchingCarrier.BranchingCarrier.carrier
      (Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 8)))).
Proof. RkCheck.certify_with 1024. Qed.
Theorem nil_type_sorted : Typed ε nil_type(𝓤 8).
Proof. RkCheck.certify_with 1024. Qed.
Theorem nil_typed : Typed ε nil nil_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem cons_type_sorted : Typed ε cons_type(𝓤 9).
Proof. RkCheck.certify_with 1024. Qed.
Theorem cons_typed : Typed ε cons cons_type.
Proof. RkCheck.certify_with 2048. Qed.

Inductive field := left | right | result.
Definition pick f (x y z:named) := match f with left=>x|right=>y|result=>z end.
Definition gen_cons x xs hx hxs := napps(NClosed BranchingCarrier.BranchingCarrier.gen_pair)
  [NClosed(BranchingCarrier.BranchingCarrier.atom GExtend);
   BranchingCarrier.BranchingCarrier.Node x xs;
   NClosed(BranchingCarrier.BranchingCarrier.gen_atom GExtend);
   napps(NClosed BranchingCarrier.BranchingCarrier.gen_pair)[x;xs;hx;hxs]].
Definition generation_type f := close(npis[(0,C);(1,C);(2,C);
  (3,App(NVar 0)(NVar 1)(NVar 2))]
  (G(pick f(NVar 0)(NVar 1)(NVar 2))))(ltac:(destruct f;reflexivity)).
Definition generation_nil f := nlams nil_args
  (match f with left=>NClosed(BranchingCarrier.BranchingCarrier.gen_atom GEmpty)
    | _=>NVar 31 end).
Definition generation_cons f := nlams(cons_codes++[(34,G(NVar 30));
  (35,G(pick f(NVar 31)(NVar 32)(NVar 33)))])
  (match f with
   | left=>gen_cons(NVar 30)(NVar 31)(NVar 34)(NVar 35)
   | right=>NVar 35
   | result=>gen_cons(NVar 30)(NVar 33)(NVar 34)(NVar 35)
   end).
Definition generation f := close(nlams[(0,C);(1,C);(2,C);
  (3,App(NVar 0)(NVar 1)(NVar 2))]
  (napps(NVar 3)[nlams[(30,C);(31,C);(32,C)]
    (G(pick f(NVar 30)(NVar 31)(NVar 32)));
    generation_nil f;generation_cons f]))(ltac:(destruct f;reflexivity)).
Theorem generation_type_sorted f : Typed ε(generation_type f)(𝓤 9).
Proof. destruct f;RkCheck.certify_with 1024. Qed.
Theorem generation_typed f : Typed ε(generation f)(generation_type f).
Proof. destruct f;RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionLists.
Print Assumptions ResourceSubstitutionLists.append_sorted.
Print Assumptions ResourceSubstitutionLists.cons_typed.
Print Assumptions ResourceSubstitutionLists.generation_typed.
