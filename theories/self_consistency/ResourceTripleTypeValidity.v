(** Actual finite-state decomposition of [A] => [L(B)] => [C] => R,
    where L(B) = [] => B. All generation is constructed. Domain acceptance
    is obtained from the complete head check, never an admission premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTypeAutomatonNative NamedBeta
 NamedInstantiation SortedLambdaCheck ResourceAnalysisEraseNative.
Import ListNotations.
Module ResourceTripleTypeValidity.
Import CommonCodes Core Structural ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Definition Nil := NClosed(BC.atom GEmpty).
Definition One a := Construct false a Nil.
Definition L b := Construct true Nil b.
Definition Tail c r := Construct true(One c)r.
Definition Rest b c r := Construct true(One(L b))(Tail c r).
Definition Head a b c r := Construct true(One a)(Rest b c r).
Definition fields := [(0,BC.C);(1,BC.C);(2,BC.C);(3,BC.C);
 (4,BC.G(NVar 0));(5,BC.G(NVar 1));(6,BC.G(NVar 2));(7,BC.G(NVar 3))].
Definition gn := NClosed(BC.gen_atom GEmpty).
Definition GOne g0 n a ga := napps g0[a;Nil;ga;n].
Definition GL g1 n b gb := napps g1[Nil;b;n;gb].
Definition GTail g0 g1 n c r gc gr := napps g1[One c;r;GOne g0 n c gc;gr].
Definition GRest g0 g1 n b c r gb gc gr := napps g1[One(L b);Tail c r;
 GOne g0 n(L b)(GL g1 n b gb);GTail g0 g1 n c r gc gr].
Definition GHead g0 g1 n a b c r ga gb gc gr := napps g1[One a;Rest b c r;
 GOne g0 n a ga;GRest g0 g1 n b c r gb gc gr].
Definition gen_body g0 g1 n := GHead g0 g1 n(NVar 0)(NVar 1)(NVar 2)(NVar 3)
 (NVar 4)(NVar 5)(NVar 6)(NVar 7).
Inductive domain_index := domain_a | domain_b | domain_c.
Definition domain_position d := match d with domain_a=>0|domain_b=>1|domain_c=>2 end.
Definition domain_body d g0 g1 n listhead arrowhead arrowtail :=
 let a:=NVar 0 in let b:=NVar 1 in let c:=NVar 2 in let r:=NVar 3 in
 let ga:=NVar 4 in let gb:=NVar 5 in let gc:=NVar 6 in let gr:=NVar 7 in
 let goa:=GOne g0 n a ga in let glb:=GL g1 n b gb in
 let golb:=GOne g0 n(L b)glb in let goc:=GOne g0 n c gc in
 let gtail:=GTail g0 g1 n c r gc gr in
 let grest:=GRest g0 g1 n b c r gb gc gr in
 let hr:=napps arrowtail[One a;Rest b c r;goa;grest;NVar 8] in
 match d with
 |domain_a=>napps listhead[a;Nil;ga;n;napps arrowhead[One a;Rest b c r;goa;grest;NVar 8]]
 |domain_b=>napps arrowtail[Nil;b;n;gb;
   napps listhead[L b;Nil;glb;n;napps arrowhead[One(L b);Tail c r;golb;gtail;hr]]]
 |domain_c=>napps listhead[c;Nil;gc;n;
   napps arrowhead[One c;r;goc;gr;napps arrowtail[One(L b);Tail c r;golb;gtail;hr]]]
 end.
Definition gen_head_type := close(npis fields(BC.G(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3))))eq_refl.
Definition domain_type d := close(npis fields
 (nArrow(Valid true(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
   (Valid true(NVar(domain_position d)))))(ltac:(destruct d;reflexivity)).
Theorem gen_head_type_sorted : Typed ε gen_head_type(𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem domain_type_sorted d : Typed ε(domain_type d)(𝓤 7).
Proof. destruct d;RkCheck.certify_with 4096. Qed.
Definition parameters := [(80,NClosed(constructor_generation_type false));
 (81,NClosed(constructor_generation_type true));(82,BC.G Nil);
 (83,NClosed(valid_elim_type false true));(84,NClosed(valid_elim_type true true));
 (85,NClosed(valid_elim_type true false))].
Definition parameter_values := [constructor_generation false;constructor_generation true;
 BC.gen_atom GEmpty;valid_elim false true;valid_elim true true;valid_elim true false].
Definition generic_gen_type := close(npis parameters(npis fields
 (BC.G(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3)))))eq_refl.
Definition generic_gen := close(nlams(parameters++fields)
 (gen_body(NVar 80)(NVar 81)(NVar 82)))eq_refl.
Definition generic_domain_type d := close(npis parameters(npis fields
 (nArrow(Valid true(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
   (Valid true(NVar(domain_position d))))))(ltac:(destruct d;reflexivity)).
Definition generic_domain d := close(nlams(parameters++fields++
 [(8,Valid true(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3)))])
 (domain_body d(NVar 80)(NVar 81)(NVar 82)(NVar 83)(NVar 84)(NVar 85)))
 (ltac:(destruct d;reflexivity)).
Lemma generic_gen_type_sorted : Typed ε generic_gen_type(𝓤 8).
Proof. RkCheck.certify_with 4096. Qed.
Lemma generic_gen_typed : Typed ε generic_gen generic_gen_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 8);
 [constructor|exact generic_gen_type_sorted|]. vm_compute;reflexivity.
Qed.
Lemma generic_domain_type_sorted d : Typed ε(generic_domain_type d)(𝓤 8).
Proof. destruct d;RkCheck.certify_with 4096. Qed.
Lemma generic_domain_typed d : Typed ε(generic_domain d)(generic_domain_type d).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 8);
 [constructor|apply generic_domain_type_sorted|]. destruct d;vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters
 (NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=constructor_generation_type false);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply constructor_generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=constructor_generation_type true);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply constructor_generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=app BC.gen(BC.atom GEmpty));
 [cbn[NamedTemplates.NamedTemplates.evaluate Nil BC.G];rewrite !lift_closed_zero;reflexivity|apply BC.gen_atom_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=valid_elim_type false true);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply valid_elim_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=valid_elim_type true true);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply valid_elim_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=valid_elim_type true false);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply valid_elim_typed|].
 constructor.
Qed.
Definition gen_head := NamedBeta.NamedBeta.apply_spine generic_gen parameter_values.
Definition domain d := NamedBeta.NamedBeta.apply_spine(generic_domain d)parameter_values.
Theorem gen_head_typed : Typed ε gen_head gen_head_type.
Proof.
 unfold gen_head;eapply NamedBeta.NamedBeta.named_spine_application with(body:=npis fields
   (BC.G(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3))))(F:=generic_gen_type);
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate| |exact generic_gen_typed].
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem domain_typed d : Typed ε(domain d)(domain_type d).
Proof.
 unfold domain;eapply NamedBeta.NamedBeta.named_spine_application with(body:=npis fields
 (nArrow(Valid true(Head(NVar 0)(NVar 1)(NVar 2)(NVar 3)))(Valid true(NVar(domain_position d)))))
 (F:=generic_domain_type d);
 [exact parameter_spine|destruct d;apply NamedTemplates.NamedTemplates.close_evaluate| |apply generic_domain_typed].
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 destruct d;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
End ResourceTripleTypeValidity.
Print Assumptions ResourceTripleTypeValidity.gen_head_typed.
Print Assumptions ResourceTripleTypeValidity.domain_typed.
