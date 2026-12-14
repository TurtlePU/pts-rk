(** Literal three-occurrence residual wiring. The raw and empty-arrow
    comparisons remain separate programs, connected by their actual Holds
    maps. Guards and the six missing reverse components are supplied here
    only to this Boolean wiring lemma, and derived by the native adapter. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceResidualTransport.
Import ListNotations.
Module ResourceTripleResidual.
Import CommonCodes Core Structural ResourceResidualTransport.ResourceResidualTransport.

(** Slots: F,A,B,C,p1,TA,p2,TB,p3,TC,AA,wrappedBB,CC,wrappedTB. *)
Definition argument p b := Join(Join(Slot p)(Slot b))Yes.
Definition input_formula :=
 Join(Join(Join(Join(Slot 0)(argument 1 10))(argument 2 11))(argument 3 12))
  (Join(Join(Slot 4)(Slot 5))
   (Join(Join(Slot 6)(Slot 7))(Join(Join(Slot 8)(Slot 9))Yes))).
Definition output_formula :=
 Join(Join(Join(Slot 0)(argument 4 5))(argument 6 13))(argument 8 9).
Definition Input h a b c p ta q tb r tc aa bb cc :=
 E.Both(E.Both(E.Both(E.Both h(E.Both(E.Both a aa)E.True))
   (E.Both(E.Both b bb)E.True))(E.Both(E.Both c cc)E.True))
  (E.Both(E.Both p ta)(E.Both(E.Both q tb)(E.Both(E.Both r tc)E.True))).
Definition Output h p ta q wtb r tc :=
 E.Both(E.Both(E.Both h(E.Both(E.Both p ta)E.True))
   (E.Both(E.Both q wtb)E.True))(E.Both(E.Both r tc)E.True).
Lemma input_layout : expression input_formula =
 Input(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 24)(NVar 25)
  (NVar 26)(NVar 27)(NVar 28)(NVar 29)(NVar 30)(NVar 31)(NVar 32).
Proof. reflexivity. Qed.
Lemma output_layout : expression output_formula =
 Output(NVar 20)(NVar 24)(NVar 25)(NVar 26)(NVar 33)(NVar 28)(NVar 29).
Proof. reflexivity. Qed.

(** Use disjoint Boolean/guard slots: the old nine-leaf helper's offset10
    would collide with the three extra self-comparison slots. *)
Fixpoint can f := match f with
 |Slot i=>NVar(100+i)|Yes=>NClosed(GT.canonical 2 true)
 |Join a b=>napps(NClosed V.and_guard)[boolean a;can a;boolean b;can b]
 end.
Fixpoint component i f h := match f with
 |Slot _=>h|Yes=>NClosed top_proof
 |Join a b=>let left:=contains i a in component i(if left then a else b)
   (napps(NClosed(V.elim left))[boolean a;can a;boolean b;can b;h])
 end.
Fixpoint rebuild_forward f h := match f with
 |Slot i=>if Nat.eqb i 13 then NApp(NVar 150)(component 7 input_formula h)
   else component i input_formula h
 |Yes=>NClosed top_proof
 |Join a b=>napps(NClosed V.intro)[boolean a;can a;boolean b;can b;
   rebuild_forward a h;rebuild_forward b h]
 end.
Fixpoint rebuild_reverse f h := match f with
 |Slot i=>if Nat.eqb i 7 then NApp(NVar 151)(component 13 output_formula h)
   else if contains i output_formula then component i output_formula h
   else NVar(160+i)
 |Yes=>NClosed top_proof
 |Join a b=>napps(NClosed V.intro)[boolean a;can a;boolean b;can b;
   rebuild_reverse a h;rebuild_reverse b h]
 end.
Definition boolean_fields := map(fun i=>(i,V.B))(seq 0 14)++
 map(fun i=>(100+i,V.Can(NVar i)))(seq 0 14).
Definition boolean_forward_map := [(150,nArrow(V.Holds(NVar 7))(V.Holds(NVar 13)))].
Definition missing := [1;2;3;10;11;12].
Definition boolean_reverse_maps := [(151,nArrow(V.Holds(NVar 13))(V.Holds(NVar 7)))]++
 map(fun i=>(160+i,V.Holds(NVar i)))missing.
Definition forward_boolean_type := close(npis(boolean_fields++boolean_forward_map)
 (nArrow(V.Holds(boolean input_formula))(V.Holds(boolean output_formula))))eq_refl.
Definition forward_boolean := close(nlams(boolean_fields++boolean_forward_map++
 [(199,V.Holds(boolean input_formula))])(rebuild_forward output_formula(NVar 199)))eq_refl.
Theorem forward_boolean_type_sorted : Typed ε forward_boolean_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem forward_boolean_typed : Typed ε forward_boolean forward_boolean_type.
Proof. RkCheck.certify_with 8192. Qed.
Definition head_boolean_type := close(npis boolean_fields
 (nArrow(V.Holds(boolean output_formula))(V.Holds(NVar 0))))eq_refl.
Definition head_boolean := close(nlams(boolean_fields++[(199,V.Holds(boolean output_formula))])
 (component 0 output_formula(NVar 199)))eq_refl.
Theorem head_boolean_type_sorted : Typed ε head_boolean_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem head_boolean_typed : Typed ε head_boolean head_boolean_type.
Proof. RkCheck.certify_with 8192. Qed.
Definition reassemble_boolean_type := close(npis(boolean_fields++boolean_reverse_maps)
 (nArrow(V.Holds(boolean output_formula))(V.Holds(boolean input_formula))))eq_refl.
Definition reassemble_boolean := close(nlams(boolean_fields++boolean_reverse_maps++
 [(199,V.Holds(boolean output_formula))])(rebuild_reverse input_formula(NVar 199)))eq_refl.
Theorem reassemble_boolean_type_sorted : Typed ε reassemble_boolean_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem reassemble_boolean_typed : Typed ε reassemble_boolean reassemble_boolean_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition program_fields := map(fun i=>(20+i,E.E))(seq 0 14)++
 map(fun i=>(50+i,V.Can(E.Eval(NVar(20+i)))))(seq 0 14).
Definition observations := map(fun i=>E.Eval(NVar(20+i)))(seq 0 14)++
 map(fun i=>NVar(50+i))(seq 0 14).
Definition program_forward_map := [(150,nArrow(E.Valid(NVar 27))(E.Valid(NVar 33)))].
Definition forward_type := close(npis(program_fields++program_forward_map)
 (nArrow(E.Valid(expression input_formula))(E.Valid(expression output_formula))))eq_refl.
Definition forward := close(nlams(program_fields++program_forward_map)
 (napps(NClosed forward_boolean)(observations++[NVar 150])))eq_refl.
Theorem forward_type_sorted : Typed ε forward_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem forward_typed : Typed ε forward forward_type.
Proof. RkCheck.certify_with 8192. Qed.
Definition head_type := close(npis program_fields
 (nArrow(E.Valid(expression output_formula))(E.Valid(NVar 20))))eq_refl.
Definition head := close(nlams program_fields(napps(NClosed head_boolean)observations))eq_refl.
Theorem head_type_sorted : Typed ε head_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem head_typed : Typed ε head head_type.
Proof. RkCheck.certify_with 8192. Qed.
Definition program_reverse_maps := [(151,nArrow(E.Valid(NVar 33))(E.Valid(NVar 27)))]++
 map(fun i=>(160+i,E.Valid(NVar(20+i))))missing.
Definition reassemble_type := close(npis(program_fields++program_reverse_maps)
 (nArrow(E.Valid(expression output_formula))(E.Valid(expression input_formula))))eq_refl.
Definition reassemble := close(nlams(program_fields++program_reverse_maps)
 (napps(NClosed reassemble_boolean)(observations++[NVar 151]++map(fun i=>NVar(160+i))missing)))eq_refl.
Theorem reassemble_type_sorted : Typed ε reassemble_type(𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem reassemble_typed : Typed ε reassemble reassemble_type.
Proof. RkCheck.certify_with 8192. Qed.
End ResourceTripleResidual.
Print Assumptions ResourceTripleResidual.forward_typed.
Print Assumptions ResourceTripleResidual.head_typed.
Print Assumptions ResourceTripleResidual.reassemble_typed.
