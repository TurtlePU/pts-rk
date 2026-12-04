(** Open the induction results at the actual physical slots chosen by the
    subject tagger, then seal the parent with both scope deductions. *)
From ManuscriptArithmeticElaboration Require Export PassScopePacket.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagInductionRules TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticLeastModelSubstitution ArithmeticScopeCarrier ArithmeticNumericEnvelopes ArithmeticCallEnvelope
 ArithmeticAdditionCancellation ArithmeticExponentLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation mv f a:=(fun i:nat=>rn f(a i)).
Local Abbreviation both:=PassScopePacket.fields.
Local Abbreviation pkt:=PassScopePacket.packet.
Definition resources Q H V S:=And (SubjectTags.model(Storage.ceiling Q)H)
 (And (model V S(Succ V))(Le(ArithmeticScopeCarrier.scope_limit(Storage.ceiling Q))V)).
Lemma resources_sub Q H V S a:subst_formula a(resources Q H V S)=resources(sub a Q)(sub a H)(sub a V)(sub a S).
Proof. unfold resources,SubjectTags.model,SubjectTags.table;cbn[subst_formula];rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,ArithmeticHornModelSubstitution.original_model_subst,
 ArithmeticScopeCarrier.scope_limit_subst,!TagPackets.ceiling_sub;cbn[sub];rewrite ?ArithmeticDigitSubstitution.lift_shift,?TagPackets.ceiling_sub;reflexivity. Qed.
Lemma resources_ren Q H V S f:rename_formula f(resources Q H V S)=resources(rn f Q)(rn f H)(rn f V)(rn f S).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,resources_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma floor G Q:derives G(Le Q(Storage.ceiling Q)).
Proof.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[|apply ArithmeticCallEnvelope.level_increases].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticNumericEnvelopes.ambient_lower].
Qed.

Definition siblings G Q H V S n k (a:nat->term):Type:=
 let child:=fun n c=>derives G(pkt Q H V S n c) in
 match k with
 | sort_case|variable_case=>unit
 | product_case=>(child n(a 7)*child(Succ n)(a 8))%type
 | lambda_case=>(child n(a 8)*child(Succ n)(a 10))%type
 | application_case=>(child n(a 7)*child n(a 8))%type
 | conversion_case=>child n(a 7)
 end.
Lemma two G Q H V S n l m r Z (p:derives G(pkt Q H V S n l))(q:derives G(pkt Q H V S m r))
 (use:forall J f,extends G J f->forall x h y j,
 derives J(both(rn f Q)(rn f H)(rn f V)(rn f S)(rn f n)(rn f l)x h)->
 derives J(both(rn f Q)(rn f H)(rn f V)(rn f S)(rn f m)(rn f r)y j)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _ p). intros J f move x h left.
 pose proof(move _ q) as next;rewrite PassScopePacket.packet_ren in next.
 eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _ next). intros K g more y j right.
 pose proof(more _ left)as first;rewrite PassScopePacket.fields_ren in first.
 rewrite !rename_term_comp in first,right. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(use K (fun i=>g(f i)) _ (rn g x)(rn g h)y j first right).
 Unshelve. intros A P. pose proof(more _ (move _ P))as out. now rewrite ArithmeticDomainSyntax.rename_formula_comp in out.
Qed.

Lemma numbers_ren G J f Q R n k a u v (act:extends G J f)(N:PassScopes.numbers G Q R n k a u v):
 PassScopes.numbers J(rn f Q)(rn f R)(rn f n)k(mv f a)(rn f u)(rn f v).
Proof. destruct k;cbn [PassScopes.numbers] in *;try exact tt.
 all:try destruct N as [l r];try split;
 first[pose proof(act _ N)as p;rewrite fact_rename in p;exact p|
 pose proof(act _ l)as p;rewrite fact_rename in p;exact p|
 pose proof(act _ r)as p;rewrite fact_rename in p;exact p|exact(act _ r)].
Qed.

Local Ltac finish k a x h y j u v nums prev kids :=
 let b:=constr:(TagInductionRules.decorate k a x h y j) in
 rewrite <-(TagInductionRules.same_node k a x h y j);
 apply (PassScopePacket.seal _ _ _ _ _ _ _ (SubjectTags.data k b)(SubjectTags.marks k b));
 eapply (PassScopes.from_children _ _ _ _ _ _ k b u v);
 [eapply and_left; eassumption|rewrite TagInductionRules.same_node;assumption|prev|
  eapply and_left, and_right; eassumption|eapply and_right, and_right; eassumption|assumption|exact nums|kids].

Theorem build G Q H V S n k a u v (models:derives G(resources Q H V S))
 (root:derives G(Le(SubjectTags.node k a)Q))(depth:derives G(Le n(Storage.ceiling Q)))
 (N:PassScopes.numbers G V S n k a u v)(children:siblings G Q H V S n k a):
 derives G(pkt Q H V S n(SubjectTags.node k a)).
Proof.
 destruct k.
 1:finish sort_case a Zero Zero Zero Zero u v N ltac:(exact tt) ltac:(exact tt).
 1:finish variable_case a Zero Zero Zero Zero u v N ltac:(exact tt) ltac:(exact tt).
 1-3:destruct children as [left right];eapply(two _ _ _ _ _ _ _ _ _ _ left right);intros J f act x h y j one other.
 4:eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _ children);intros J f act x h one.
 all:rewrite PassScopePacket.packet_ren,TagInductionRules.node_ren;
 pose proof(act _ models)as M;rewrite resources_ren in M;
 pose proof(act _ root)as bound;cbn[rename_formula]in bound;rewrite TagInductionRules.node_ren in bound;
 pose proof(act _ depth)as level;cbn[rename_formula]in level;rewrite TagPackets.ceiling_ren in level;
 pose proof(numbers_ren _ _ _ _ _ _ _ _ _ _ act N) as nums.
 all:let reg:=constr:(mv f a) in
 lazymatch goal with
 | |-derives _ (pkt _ _ _ _ _ (SubjectTags.node ?k _))=>
   tryif is_var other then
   finish k reg x h y j (rn f u) (rn f v) nums
   ltac:(split;apply LeafOccurrence.evidence_of;first[exact(and_left _ _ _ one)|exact(and_left _ _ _ other)])
   ltac:(split;first[exact(and_right _ _ _ one)|exact(and_right _ _ _ other)])
   else finish k reg x h Zero Zero (rn f u) (rn f v) nums
   ltac:(apply LeafOccurrence.evidence_of;exact(and_left _ _ _ one)) ltac:(exact(and_right _ _ _ one))
 end.
Qed.
Print Assumptions build.
