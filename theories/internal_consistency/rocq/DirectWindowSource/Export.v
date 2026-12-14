(** The actual wire terms depend on the BottomQuery opcode and on the
    address profile. The public ground observer is Query.at_pair. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Matrix Proposition Sheet Ports Order Query Use Fixed Controls Public Rectangle.
From DirectWindowSource Require Witness.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes DirectRStructural.Structural.
Definition K : Term nat 0 := Query.K bottom_query true.
Definition t : Term nat 0 := Query.t bottom_query.
Definition dictionary := labels Witness.data.
Definition rules := layout Witness.data 0.
Theorem identifies : Query.code bottom_query dictionary rules = K.
Proof. unfold Query.code,dictionary,rules;now rewrite Order.closed_sheet. Qed.
Theorem formed : Typed ε K(𝓤 3).
Proof. apply Query.formed. Qed.
Theorem typed : Typed ε t K.
Proof. exact(Query.typed bottom_query). Qed.
Definition ranges em upper bound :=
 proj1_sig(Rectangle.common em dictionary rules (public Witness.data) bottom_query upper bound).
Theorem readable em upper bound p w (first:p<=upper)(second:w<=bound) :
 Public.run bottom_query dictionary rules p w (ranges em upper bound)<>None.
Proof.
 apply Rectangle.all_return;[exact(Fixed.root Witness.A Witness.data Witness.scoped)|
 exact(Fixed.nonempty Witness.data)|exact first|exact second].
Qed.
Definition take {X:Type}(entry:option X)(ready:entry<>None):X :=
 match entry as a return a<>None->X with
 | Some x=>fun _=>x | None=>fun no=>False_rect _ (no eq_refl) end ready.
Definition at_pair (em:forall P:Prop,or P (~P)) p w : built ε(Arrow K (Arrow(Fold.truth(Observation.accepts Witness.A p w))Bottom)).
Proof.
 rewrite <- identifies;exact(take _ (readable em p w p w (le_n _) (le_n _))).
Defined.
Definition refute (em:forall P:Prop,or P (~P)) p w (accepts:Observation.accepts Witness.A p w=true) : built ε(Arrow K Bottom).
Proof.
 rewrite <- identifies;eapply take,Public.attack_returns;[exact accepts|exact(readable em p w p w (le_n _) (le_n _))].
Defined.
Definition u em p w accepts := proj1_sig(refute em p w accepts).
Theorem application em p w accepts : Typed ε (app(u em p w accepts)t)Bottom.
Proof. exact(arrow_application _ _ _ _ _ (proj2_sig(refute em p w accepts))typed). Qed.
Definition cyclic em := Query.attack em proof_query Controls.names Controls.rules Controls.permitted Controls.address
 ltac:(change(0<1);constructor) Observation.identity_code _ (proj2_sig Observation.identity_trace).
Theorem genuine em : Typed ε (proj1_sig(cyclic em))(Arrow(Query.K proof_query false)Bottom).
Proof. exact(proj2_sig(cyclic em)). Qed.
Print Assumptions identifies.
Print Assumptions formed.
Print Assumptions typed.
Print Assumptions readable.
Print Assumptions at_pair.
Print Assumptions refute.
Print Assumptions application.
Print Assumptions genuine.
