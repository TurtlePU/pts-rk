(** Residual wiring for the joint substitution traversal.  The bundle retains
    canonicality of all three computed residuals and the forward SAME-U1
    validity map.  Its U5 fibre permits one fold to construct the guards used
    by the map; no child guard or target validity is an admission premise. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceExpressionValidity
  SortedLambdaCheck.
Import ListNotations.
Module ResourceSubstitutionWalkResidual.
Import CommonCodes Core Structural.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module GT := GuardedTables.GuardedTables.
Module L := LowValidityRankPilot.LowValidityRankPilot.

Definition Can p := V.Can(E.Eval p).
Definition Map p q needs := nArrow(E.Valid needs)(nArrow(E.Valid p)(E.Valid q)).
Definition payload p q needs :=
 [(202,Can p);(203,Can q);(204,Can needs);(205,Map p q needs)].
Definition Bundle p q needs := npis[(200,NSort 4);
 (201,npis(payload p q needs)(NVar 200))](NVar 200).
Definition pack p q needs cp cq cn f := nlams[(200,NSort 4);
 (201,npis(payload p q needs)(NVar 200))]
 (napps(NVar 201)[cp;cq;cn;f]).
Definition TrueCan := NClosed(GT.canonical 2 true).
Definition and_can p cp q cq :=
 napps(NClosed V.and_guard)[E.Eval p;cp;E.Eval q;cq].
Definition project left p cp q cq h :=
 napps(NClosed(V.elim left))[E.Eval p;cp;E.Eval q;cq;h].
Definition join p cp q cq hp hq :=
 napps(NClosed V.intro)[E.Eval p;cp;E.Eval q;cq;hp;hq].

Definition bundle_type := close(npis[(0,E.E);(1,E.E);(2,E.E)](NSort 5))eq_refl.
Definition bundle := close(nlams[(0,E.E);(1,E.E);(2,E.E)]
 (Bundle(NVar 0)(NVar 1)(NVar 2)))eq_refl.
Theorem bundle_type_sorted : Typed ε bundle_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem bundle_sorted : Typed ε bundle bundle_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition identical_type := close(npis[(0,E.E);(1,Can(NVar 0))]
 (Bundle(NVar 0)(NVar 0)E.True))eq_refl.
Definition identical := close(nlams[(0,E.E);(1,Can(NVar 0))]
 (pack(NVar 0)(NVar 0)E.True(NVar 1)(NVar 1)TrueCan
  (nlams[(210,E.Valid E.True);(211,E.Valid(NVar 0))](NVar 211))))eq_refl.
Theorem identical_type_sorted : Typed ε identical_type(𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem identical_typed : Typed ε identical identical_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition selected_type := close(npis[(0,E.E);(1,E.E);
 (2,Can(NVar 0));(3,Can(NVar 1))]
 (Bundle(NVar 0)(NVar 1)(NVar 1)))eq_refl.
Definition selected := close(nlams[(0,E.E);(1,E.E);
 (2,Can(NVar 0));(3,Can(NVar 1))]
 (pack(NVar 0)(NVar 1)(NVar 1)(NVar 2)(NVar 3)(NVar 3)
  (nlams[(210,E.Valid(NVar 1));(211,E.Valid(NVar 0))](NVar 210))))eq_refl.
Theorem selected_type_sorted : Typed ε selected_type(𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem selected_typed : Typed ε selected selected_type.
Proof. RkCheck.certify_with 2048. Qed.

(** The argument-list case retains the literal comparison leaf between the
    head and tail.  Its truth is forwarded from the source, never inferred
    from Boolean canonicality. *)
Definition joined (arguments:bool) p q b :=
 if arguments then E.Both(E.Both p(E.Leaf b))q else E.Both p q.
Definition joined_can (arguments:bool) p cp q cq b cb :=
 if arguments then and_can(E.Both p(E.Leaf b))(and_can p cp(E.Leaf b)cb)q cq
 else and_can p cp q cq.
Definition joined_left (arguments:bool) p cp q cq b cb h :=
 if arguments then project true p cp(E.Leaf b)cb
  (project true(E.Both p(E.Leaf b))(and_can p cp(E.Leaf b)cb)q cq h)
 else project true p cp q cq h.
Definition joined_right (arguments:bool) p cp q cq b cb h :=
 if arguments then project false(E.Both p(E.Leaf b))
  (and_can p cp(E.Leaf b)cb)q cq h
 else project false p cp q cq h.
Definition joined_compare p cp q cq b cb h :=
 project false p cp(E.Leaf b)cb
  (project true(E.Both p(E.Leaf b))(and_can p cp(E.Leaf b)cb)q cq h).

Definition combine_fields := [(0,E.E);(1,E.E);(2,E.E);
 (3,E.E);(4,E.E);(5,E.E);(6,V.B);(7,V.Can(NVar 6));
 (8,Bundle(NVar 0)(NVar 1)(NVar 2));
 (9,Bundle(NVar 3)(NVar 4)(NVar 5))].
Definition combine_result arguments :=
 Bundle(joined arguments(NVar 0)(NVar 3)(NVar 6))
       (joined arguments(NVar 1)(NVar 4)(NVar 6))(E.Both(NVar 2)(NVar 5)).
Definition combine_type arguments := close(npis combine_fields(combine_result arguments))
 (ltac:(destruct arguments;reflexivity)).
Definition first_payload := [(220,Can(NVar 0));(221,Can(NVar 1));
 (222,Can(NVar 2));(223,Map(NVar 0)(NVar 1)(NVar 2))].
Definition second_payload := [(230,Can(NVar 3));(231,Can(NVar 4));
 (232,Can(NVar 5));(233,Map(NVar 3)(NVar 4)(NVar 5))].
Definition first_valid arguments := napps(NVar 223)
 [project true(NVar 2)(NVar 222)(NVar 5)(NVar 232)(NVar 210);
  joined_left arguments(NVar 0)(NVar 220)(NVar 3)(NVar 230)
    (NVar 6)(NVar 7)(NVar 211)].
Definition second_valid arguments := napps(NVar 233)
 [project false(NVar 2)(NVar 222)(NVar 5)(NVar 232)(NVar 210);
  joined_right arguments(NVar 0)(NVar 220)(NVar 3)(NVar 230)
    (NVar 6)(NVar 7)(NVar 211)].
Definition combine_map arguments := nlams
 [(210,E.Valid(E.Both(NVar 2)(NVar 5)));
  (211,E.Valid(joined arguments(NVar 0)(NVar 3)(NVar 6)))]
 (if arguments then
  join(E.Both(NVar 1)(E.Leaf(NVar 6)))
   (and_can(NVar 1)(NVar 221)(E.Leaf(NVar 6))(NVar 7))
   (NVar 4)(NVar 231)
   (join(NVar 1)(NVar 221)(E.Leaf(NVar 6))(NVar 7)
    (first_valid true)
    (joined_compare(NVar 0)(NVar 220)(NVar 3)(NVar 230)
     (NVar 6)(NVar 7)(NVar 211)))
   (second_valid true)
 else join(NVar 1)(NVar 221)(NVar 4)(NVar 231)
   (first_valid false)(second_valid false)).
Definition combine_body arguments := nlams[(200,NSort 4);
 (201,npis(payload(joined arguments(NVar 0)(NVar 3)(NVar 6))
  (joined arguments(NVar 1)(NVar 4)(NVar 6))(E.Both(NVar 2)(NVar 5)))(NVar 200))]
 (napps(NVar 8)[NVar 200;nlams first_payload
  (napps(NVar 9)[NVar 200;nlams second_payload
   (napps(NVar 201)
    [joined_can arguments(NVar 0)(NVar 220)(NVar 3)(NVar 230)(NVar 6)(NVar 7);
     joined_can arguments(NVar 1)(NVar 221)(NVar 4)(NVar 231)(NVar 6)(NVar 7);
     and_can(NVar 2)(NVar 222)(NVar 5)(NVar 232);combine_map arguments])])]).
Definition combine arguments := close(nlams combine_fields(combine_body arguments))
 (ltac:(destruct arguments;reflexivity)).
Theorem combine_type_sorted arguments : Typed ε(combine_type arguments)(𝓤 6).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem combine_typed arguments : Typed ε(combine arguments)(combine_type arguments).
Proof. destruct arguments;RkCheck.certify_with 8192. Qed.

Definition extract_fields := [(0,E.E);(1,E.E);(2,E.E);
 (3,Bundle(NVar 0)(NVar 1)(NVar 2))].
Definition projection_type which := match which with
 |0=>Can(NVar 0)|1=>Can(NVar 1)|2=>Can(NVar 2)
 |_=>Map(NVar 0)(NVar 1)(NVar 2)end.
Definition projection_value which := NVar(match which with
 |0=>202|1=>203|2=>204|_=>205 end).
Definition extract_type which := close(npis extract_fields(projection_type which))
 (ltac:(destruct which as[|[|[|which]]];reflexivity)).
Definition extract which := close(nlams extract_fields
 (NApp(napps(NVar 3)
  [nArrow(NClosed L.unit3)(projection_type which);
   nlams(payload(NVar 0)(NVar 1)(NVar 2)++[(210,NClosed L.unit3)])
    (projection_value which)])(NClosed L.star3)))
 (ltac:(destruct which as[|[|[|which]]];reflexivity)).
Theorem extract_type_sorted which : Typed ε(extract_type which)(𝓤 6).
Proof. destruct which as[|[|[|which]]];RkCheck.certify_with 2048. Qed.
Theorem extract_typed which : Typed ε(extract which)(extract_type which).
Proof. destruct which as[|[|[|which]]];RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionWalkResidual.
Print Assumptions ResourceSubstitutionWalkResidual.bundle_sorted.
Print Assumptions ResourceSubstitutionWalkResidual.identical_typed.
Print Assumptions ResourceSubstitutionWalkResidual.selected_typed.
Print Assumptions ResourceSubstitutionWalkResidual.combine_typed.
Print Assumptions ResourceSubstitutionWalkResidual.extract_typed.
