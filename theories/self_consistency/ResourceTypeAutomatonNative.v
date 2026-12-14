(** Actual original-PTS implementation of the resource type/list recognizer.
    The finite state carrier has sort U1 and is a legal result of C1's U1 fold.
    No whole resource-checker answer or validity premise is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalComparisonFolds LowValidityRankPilot BranchingCarrier
  BranchingCarrierValidity ResourceTypeAutomaton ResourceTyping.
Import ListNotations.
Module ResourceTypeAutomatonNative.
Import CommonCodes Core Structural.
Module A := ResourceTypeAutomaton.ResourceTypeAutomaton.
Module BC := BranchingCarrier.BranchingCarrier.
Module GT := GuardedTables.GuardedTables.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module R := ResourceTyping.ResourceTyping.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Definition state_fields := [(90,NSort 0)]++
  map(fun s=>(100+A.index s,NVar 90)) A.states.
Definition state_type := close(npis state_fields(NVar 90))eq_refl.
Definition S := NClosed state_type.
Definition point s := close(nlams state_fields(NVar(100+A.index s)))
  (ltac:(destruct s;reflexivity)).
Definition select x xs := napps x (NVar 90::xs).
Definition step := close(nlams ([(0,S);(1,S)]++state_fields)
  (select(NVar 0)(map(fun a=>select(NVar 1)
    (map(fun b=>NVar(100+A.index(A.pair_state a b)))A.states))A.states)))eq_refl.
Definition classify := close(NLam 0 BC.C(napps(NVar 0)
  ([S]++map(fun t=>NClosed(point(A.atom_state t)))InternalCarrier.InternalCarrier.tags++
    [NClosed step])))eq_refl.
Definition Classify x := NApp(NClosed classify)x.
Definition accepts (which:bool) s := if which then A.is_type s else A.is_types s.
Definition probe which := close(nlams [(0,S);(90,NSort 0);(91,NVar 90);(92,NVar 90)]
  (select(NVar 0)(map(fun s=>NVar(if accepts which s then 91 else 92))A.states)))
  (ltac:(destruct which;reflexivity)).
Definition checker which := close(NLam 0 BC.C
  (NApp(NClosed(probe which))(Classify(NVar 0))))eq_refl.
Definition Check which x := NApp(NClosed(checker which))x.
Definition Valid which x := BC.Holds(Check which x).
Definition validity which := close(NLam 0 BC.C(Valid which(NVar 0)))eq_refl.
Theorem state_sorted : Typed ε state_type (𝓤 1).
Proof. RkCheck.certify_with 128. Qed.
Theorem point_typed s : Typed ε (point s) state_type.
Proof. destruct s;RkCheck.certify_with 128. Qed.
Theorem step_typed : Typed ε step (Arrow state_type(Arrow state_type state_type)).
Proof. RkCheck.certify_with 256. Qed.
Theorem classify_typed : Typed ε classify (Arrow BC.carrier state_type).
Proof. RkCheck.certify_with 512. Qed.
Theorem probe_typed which : Typed ε (probe which)(Arrow state_type GT.boolean).
Proof. destruct which;RkCheck.certify_with 256. Qed.
Theorem checker_typed which : Typed ε (checker which)(Arrow BC.carrier GT.boolean).
Proof. destruct which;RkCheck.certify_with 512. Qed.
Theorem validity_sorted which : Typed ε (validity which)(Arrow BC.carrier(𝓤 1)).
Proof. destruct which;RkCheck.certify_with 512. Qed.

Definition classify_at {n}(x:Term nat n) := app(lift_closed classify)x.
Definition step_at {n}(x y:Term nat n) := app(app(lift_closed step)x)y.
Theorem step_points_beta a b : step_at(point a)(point b) =ᵝ point(A.pair_state a b).
Proof. destruct a,b;apply(RkEval.convert_equal_sound 256);vm_compute;reflexivity. Qed.
Theorem classify_atom_beta t : classify_at(BC.atom t) =ᵝ point(A.atom_state t).
Proof. destruct t;apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Lemma classify_pair_schema :
 classify_at(BC.PairTerm(@var nat 2(fsucc fzero))(var fzero)) =ᵝ
 step_at(classify_at(var(fsucc fzero)))(classify_at(var fzero)).
Proof. apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Lemma classify_pair_beta (x y:closed_term) :
 classify_at(BC.PairTerm x y) =ᵝ step_at(classify_at x)(classify_at y).
Proof.
 pose proof(replace_equiv(fin_match y(fin_match x(fun i:Fin 0=>match i with end)))
  _ _ classify_pair_schema)as H.
 unfold classify_at,step_at,BC.PairTerm in *;structural_substitution_in H;exact H.
Qed.
Theorem classify_quote_beta c : app classify(BC.quote c) =ᵝ point(A.classify c).
Proof.
 induction c as[t|x IHx y IHy];cbn[BC.quote A.classify].
 - exact(classify_atom_beta t).
 - etransitivity;[apply classify_pair_beta|].
   transitivity (step_at(point(A.classify x))(point(A.classify y)));
     [unfold step_at;apply beta_app;
       [apply beta_app;[reflexivity|exact IHx]|exact IHy]|apply step_points_beta].
Qed.
Theorem probe_point_beta which s : app(probe which)(point s) =ᵝ GT.point(accepts which s).
Proof. destruct which,s;apply(RkEval.convert_equal_sound 256);vm_compute;reflexivity. Qed.
Lemma checker_schema which :
 app(lift_closed(checker which))(@var nat 1 fzero) =ᵝ
 app(lift_closed(probe which))(classify_at(var fzero)).
Proof. destruct which;apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Theorem checker_quote_beta which c :
 app(checker which)(BC.quote c) =ᵝ
 GT.point(if which then R.typeb c else R.typesb c).
Proof.
 pose proof(replace_equiv(fin_match(BC.quote c)(fun i:Fin 0=>match i with end))
  _ _ (checker_schema which))as H.
 unfold classify_at in H;structural_substitution_in H.
 etransitivity;[exact H|].
 transitivity (app(probe which)(point(A.classify c)));
   [apply beta_app;[reflexivity|apply classify_quote_beta]|].
 rewrite <-A.typeb_exact,<-A.typesb_exact.
 change (app(probe which)(point(A.classify c)) =ᵝ GT.point(accepts which(A.classify c))).
 apply probe_point_beta.
Qed.

(** State-generation evidence is independent of either accepting state.
    Its exact motive rank is two, and the output guard is opened before
    eliminating the input guards. No state canonicity is assumed. *)
Definition state_can_fields := [(400,nArrow S(NSort 2))]++
  map(fun s=>(410+A.index s,NApp(NVar 400)(NClosed(point s)))) A.states.
Definition CanState x := npis state_can_fields(NApp(NVar 400)x).
Definition state_can := close(NLam 0 S(CanState(NVar 0)))eq_refl.
Definition state_canonical s := close(nlams state_can_fields(NVar(410+A.index s)))
  (ltac:(destruct s;reflexivity)).
Definition Step x y := napps(NClosed step)[x;y].
Definition Probe which x := NApp(NClosed(probe which))x.
Definition state_args := [(20,S);(21,CanState(NVar 20));
  (22,S);(23,CanState(NVar 22))].
Definition state_cases2 (P:named->named->named) (branch:A.state->A.state->named)
  (x gx y gy:named) := napps gx
  (NLam 50 S(P(NVar 50)y)::map(fun a=>napps gy
    (NLam 51 S(P(NClosed(point a))(NVar 51))::map(branch a)A.states))A.states).
Definition step_guard_type := close(npis state_args
  (CanState(Step(NVar 20)(NVar 22))))eq_refl.
Definition step_guard := close(nlams(state_args++state_can_fields)
  (state_cases2(fun x y=>NApp(NVar 400)(Step x y))
    (fun a b=>NVar(410+A.index(A.pair_state a b)))
    (NVar 20)(NVar 21)(NVar 22)(NVar 23)))eq_refl.
Theorem state_can_sorted : Typed ε state_can(Arrow state_type(𝓤 3)).
Proof. RkCheck.certify_with 256. Qed.
Theorem state_canonical_typed s :
 Typed ε (state_canonical s)(app state_can(point s)).
Proof. destruct s;RkCheck.certify_with 256. Qed.
Theorem step_guard_type_sorted : Typed ε step_guard_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem step_guard_typed : Typed ε step_guard step_guard_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition probe_guard_type which := close(npis[(20,S);(21,CanState(NVar 20))]
  (GT.Can 2(Probe which(NVar 20))))(ltac:(destruct which;reflexivity)).
Definition probe_guard which := close(nlams([(20,S);(21,CanState(NVar 20))]++
  [(40,nArrow GT.B(NSort 2));(41,NApp(NVar 40)GT.T);(42,NApp(NVar 40)GT.F)])
  (napps(NVar 21)(NLam 50 S(NApp(NVar 40)(Probe which(NVar 50)))::
    map(fun s=>NVar(if accepts which s then 41 else 42))A.states)))
  (ltac:(destruct which;reflexivity)).
Theorem probe_guard_type_sorted which : Typed ε (probe_guard_type which)(𝓤 4).
Proof. destruct which;RkCheck.certify_with 512. Qed.
Theorem probe_guard_typed which : Typed ε (probe_guard which)(probe_guard_type which).
Proof. destruct which;RkCheck.certify_with 512. Qed.

Definition generated_state x := nArrow(NClosed L.unit3)(CanState(Classify x)).
Definition state_motive := NLam 201 BC.C(generated_state(NVar 201)).
Definition state_atom_guard t := NLam 210(NClosed L.unit3)
  (NClosed(state_canonical(A.atom_state t))).
Definition state_pair_guard := nlams[(201,BC.C);(202,BC.C);
  (206,generated_state(NVar 201));(207,generated_state(NVar 202));
  (210,NClosed L.unit3)]
  (napps(NClosed step_guard)[Classify(NVar 201);NApp(NVar 206)(NVar 210);
    Classify(NVar 202);NApp(NVar 207)(NVar 210)]).
Definition classify_guard_type := close(npis[(0,BC.C);(1,BC.G(NVar 0))]
  (CanState(Classify(NVar 0))))eq_refl.
Definition classify_guard := close(nlams[(0,BC.C);(1,BC.G(NVar 0))]
  (NApp(napps(NVar 1)([state_motive]++
    map state_atom_guard InternalCarrier.InternalCarrier.tags++[state_pair_guard]))
    (NClosed L.star3)))eq_refl.
Theorem classify_guard_type_sorted : Typed ε classify_guard_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem classify_guard_typed : Typed ε classify_guard classify_guard_type.
Proof. RkCheck.certify_with 2048. Qed.
Definition checker_guard_type which := close(npis[(0,BC.C);(1,BC.G(NVar 0))]
  (GT.Can 2(Check which(NVar 0))))(ltac:(destruct which;reflexivity)).
Definition checker_guard which := close(nlams[(0,BC.C);(1,BC.G(NVar 0))]
  (napps(NClosed(probe_guard which))[Classify(NVar 0);
    napps(NClosed classify_guard)[NVar 0;NVar 1]]))
  (ltac:(destruct which;reflexivity)).
Theorem checker_guard_type_sorted which : Typed ε (checker_guard_type which)(𝓤 7).
Proof. destruct which;RkCheck.certify_with 1024. Qed.
Theorem checker_guard_typed which : Typed ε (checker_guard which)(checker_guard_type which).
Proof. destruct which;RkCheck.certify_with 2048. Qed.


(** These are the actual raw resource type and type-list constructors.
    Their local validity laws consume independent generation of BOTH fields;
    they do not supply either a checker result or a resource derivation. *)
Definition constructor_tag (which:bool) := if which then TPi else GExtend.
Definition Construct which x y := BC.Node(NClosed(BC.atom(constructor_tag which)))
  (BC.Node x y).
Definition ConstructState which x y := Step(NClosed(point(A.atom_state(constructor_tag which))))
  (Step x y).
Definition StateValid which x := BC.Holds(Probe which x).
Definition constructor_intro_relation which x y :=
 nArrow(StateValid(negb which)x)(nArrow(StateValid which y)
   (StateValid which(ConstructState which x y))).
Definition constructor_intro_case which a b := nlams
 [(60,StateValid(negb which)(NClosed(point a)));
  (61,StateValid which(NClosed(point b)))]
 (NVar(if accepts(negb which)a then 61 else 60)).
Definition constructor_intro_type which := close(npis state_args
 (constructor_intro_relation which(NVar 20)(NVar 22)))
 (ltac:(destruct which;reflexivity)).
Definition constructor_intro which := close(nlams state_args
 (state_cases2(constructor_intro_relation which)(constructor_intro_case which)
  (NVar 20)(NVar 21)(NVar 22)(NVar 23)))
 (ltac:(destruct which;reflexivity)).
Theorem constructor_intro_type_sorted which : Typed ε(constructor_intro_type which)(𝓤 4).
Proof. destruct which;RkCheck.certify_with 1024. Qed.
Theorem constructor_intro_typed which : Typed ε(constructor_intro which)(constructor_intro_type which).
Proof. destruct which;RkCheck.certify_with 2048. Qed.
Definition constructor_elim_relation which (left:bool) x y :=
 nArrow(StateValid which(ConstructState which x y))
   (StateValid(if left then negb which else which)(if left then x else y)).
Definition constructor_elim_case which (left:bool) a b :=
 NLam 60(StateValid which(ConstructState which(NClosed(point a))(NClosed(point b))))
 (if accepts(if left then negb which else which)(if left then a else b)
  then NClosed top_proof else NVar 60).
Definition constructor_elim_type which left := close(npis state_args
 (constructor_elim_relation which left(NVar 20)(NVar 22)))
 (ltac:(destruct which,left;reflexivity)).
Definition constructor_elim which left := close(nlams state_args
 (state_cases2(constructor_elim_relation which left)(constructor_elim_case which left)
  (NVar 20)(NVar 21)(NVar 22)(NVar 23)))
 (ltac:(destruct which,left;reflexivity)).
Theorem constructor_elim_type_sorted which left : Typed ε(constructor_elim_type which left)(𝓤 4).
Proof. destruct which,left;RkCheck.certify_with 1024. Qed.
Theorem constructor_elim_typed which left :
 Typed ε(constructor_elim which left)(constructor_elim_type which left).
Proof. destruct which,left;RkCheck.certify_with 2048. Qed.

Definition raw_args := [(0,BC.C);(1,BC.C);(2,BC.G(NVar 0));(3,BC.G(NVar 1))].
Definition observed_args := [Classify(NVar 0);
 napps(NClosed classify_guard)[NVar 0;NVar 2];Classify(NVar 1);
 napps(NClosed classify_guard)[NVar 1;NVar 3]].
Definition valid_intro_type which := close(npis raw_args
 (nArrow(Valid(negb which)(NVar 0))(nArrow(Valid which(NVar 1))
  (Valid which(Construct which(NVar 0)(NVar 1))))))
 (ltac:(destruct which;reflexivity)).
Definition valid_intro which := close(nlams raw_args
 (napps(NClosed(constructor_intro which))observed_args))
 (ltac:(destruct which;reflexivity)).
Theorem valid_intro_type_sorted which : Typed ε(valid_intro_type which)(𝓤 7).
Proof. destruct which;RkCheck.certify_with 2048. Qed.
Theorem valid_intro_typed which : Typed ε(valid_intro which)(valid_intro_type which).
Proof. destruct which;RkCheck.certify_with 4096. Qed.
Definition valid_elim_type which (left:bool) := close(npis raw_args
 (nArrow(Valid which(Construct which(NVar 0)(NVar 1)))
  (Valid(if left then negb which else which)(NVar(if left then 0 else 1)))))
 (ltac:(destruct which,left;reflexivity)).
Definition valid_elim which left := close(nlams raw_args
 (napps(NClosed(constructor_elim which left))observed_args))
 (ltac:(destruct which,left;reflexivity)).
Theorem valid_elim_type_sorted which left : Typed ε(valid_elim_type which left)(𝓤 7).
Proof. destruct which,left;RkCheck.certify_with 2048. Qed.
Theorem valid_elim_typed which left :
 Typed ε(valid_elim which left)(valid_elim_type which left).
Proof. destruct which,left;RkCheck.certify_with 4096. Qed.

Definition constructor_generation_type which := close(npis raw_args
 (BC.G(Construct which(NVar 0)(NVar 1))))
 (ltac:(destruct which;reflexivity)).
Definition constructor_generation which := close(nlams raw_args
 (napps(NClosed BC.gen_pair)[NClosed(BC.atom(constructor_tag which));
  BC.Node(NVar 0)(NVar 1);NClosed(BC.gen_atom(constructor_tag which));
  napps(NClosed BC.gen_pair)[NVar 0;NVar 1;NVar 2;NVar 3]]))
 (ltac:(destruct which;reflexivity)).
Theorem constructor_generation_type_sorted which :
 Typed ε(constructor_generation_type which)(𝓤 7).
Proof. destruct which;RkCheck.certify_with 1024. Qed.
Theorem constructor_generation_typed which :
 Typed ε(constructor_generation which)(constructor_generation_type which).
Proof. destruct which;RkCheck.certify_with 2048. Qed.

Definition constructor_at {n}(which:bool)(x y:Term nat n) :=
 BC.PairTerm(lift_closed(BC.atom(constructor_tag which)))(BC.PairTerm x y).
Theorem constructor_quote which x y :
 constructor_at which(BC.quote x)(BC.quote y) =
 BC.quote(if which then R.arrow x y else R.rcons x y).
Proof. destruct which;reflexivity. Qed.
Definition initial_tag (which:bool) := if which then NZero else GEmpty.
Definition initial_validity which := close(Valid which(NClosed(BC.atom(initial_tag which))))
 (ltac:(destruct which;reflexivity)).
Theorem initial_validity_sorted which : Typed ε(initial_validity which)(𝓤 1).
Proof. destruct which;RkCheck.certify_with 512. Qed.
Theorem initial_validity_typed which : Typed ε top_proof(initial_validity which).
Proof. destruct which;RkCheck.certify_with 512. Qed.

End ResourceTypeAutomatonNative.
Print Assumptions ResourceTypeAutomatonNative.classify_typed.
Print Assumptions ResourceTypeAutomatonNative.checker_typed.
Print Assumptions ResourceTypeAutomatonNative.checker_quote_beta.

Print Assumptions ResourceTypeAutomatonNative.step_guard_typed.
Print Assumptions ResourceTypeAutomatonNative.probe_guard_typed.
Print Assumptions ResourceTypeAutomatonNative.classify_guard_typed.
Print Assumptions ResourceTypeAutomatonNative.checker_guard_typed.

Print Assumptions ResourceTypeAutomatonNative.valid_intro_typed.
Print Assumptions ResourceTypeAutomatonNative.valid_elim_typed.
Print Assumptions ResourceTypeAutomatonNative.constructor_generation_typed.
Print Assumptions ResourceTypeAutomatonNative.constructor_quote.
Print Assumptions ResourceTypeAutomatonNative.initial_validity_typed.
