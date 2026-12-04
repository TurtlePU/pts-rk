(** The bounded invariant for scope of both outputs of an original typing
    derivation. The query contains the coded depth and its numerical value. *)
From ManuscriptArithmeticElaboration Require Export PassScopes.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets TagInductionRules.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticNaturalFunctionality
 ArithmeticScopeCarrier ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticGroundHornSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation sub := subst_term.
Definition fields Q H V S n c x h := And (TagPackets.ready_formula Q H c x h) (PassScopes.pair V S n x h).
Definition packet Q H V S n c := ArithmeticBoundedQuantifierBlocks.exists_block 2 (Storage.ceiling Q)
 (fields (up 2 Q) (up 2 H) (up 2 V) (up 2 S) (up 2 n) (up 2 c) (Var 1) (Var 0)).
Lemma fields_sub Q H V S n c x h a : subst_formula a (fields Q H V S n c x h) =
 fields (sub a Q) (sub a H) (sub a V) (sub a S) (sub a n) (sub a c) (sub a x) (sub a h).
Proof. unfold fields,PassScopes.pair,PassScopes.scoped;cbn [subst_formula];rewrite TagPackets.formula_sub,!fact_subst;reflexivity. Qed.
Lemma fields_ren Q H V S n c x h f : rename_formula f (fields Q H V S n c x h) =
 fields (rn f Q) (rn f H) (rn f V) (rn f S) (rn f n) (rn f c) (rn f x) (rn f h).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,fields_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma packet_sub Q H V S n c a : subst_formula a (packet Q H V S n c) =
 packet (sub a Q) (sub a H) (sub a V) (sub a S) (sub a n) (sub a c).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,TagPackets.ceiling_sub,fields_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma packet_ren Q H V S n c f : rename_formula f (packet Q H V S n c) =
 packet (rn f Q) (rn f H) (rn f V) (rn f S) (rn f n) (rn f c).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,packet_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma seal G Q H V S n c x h (F:derives G(fields Q H V S n c x h)):derives G(packet Q H V S n c).
Proof. pose(a:=fun i=>nth i [h;x] Zero). pose (r:=and_left _ _ _ (and_left _ _ _ F)).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ a).
 - intros [|[|i]] ok;try lia; apply ArithmeticDiscreteOrder.reflects;
   first [exact(field_bound _ _ _ _ _ 2 r)|exact(field_bound _ _ _ _ _ 1 r)].
 - rewrite fields_sub,!ArithmeticLocalAssignments.assign_up;exact F.
Qed.
Lemma open_fields G Q H V S n c Z (P:derives G(packet Q H V S n c))
 (use:forall J f, extends G J f -> forall x h, derives J(fields (rn f Q)(rn f H)(rn f V)(rn f S)(rn f n)(rn f c)x h)
 -> derives J(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P].
 apply(use _ (fun i=>2+i) ltac:(intros A D;apply under,ArithmeticBoundedQuantifierBlocks.push,D) (Var 1)(Var 0));apply here.
Qed.

Definition point e c j d D t A n := Imp (Eq j (tj d D t A))
 (Imp (fact(e 1)(Succ(e 0))Natural[d;n]) (packet(e 0)(e 2)(e 3)(e 4)n c)).
Definition claim (e:nat->term) c j := ArithmeticBoundedQuantifierBlocks.alls 5 (e 0)
 (point (fun i=>up 5(e i))(up 5 c)(up 5 j)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition template:=claim (fun i=>Var(2+i))(Var 1)(Var 0).
Lemma point_sub e c j d D t A n a:subst_formula a(point e c j d D t A n)=
 point(fun i=>sub a(e i))(sub a c)(sub a j)(sub a d)(sub a D)(sub a t)(sub a A)(sub a n).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,packet_sub;reflexivity. Qed.
Lemma claim_sub e c j a:subst_formula a(claim e c j)=claim(fun i=>sub a(e i))(sub a c)(sub a j).
Proof. unfold claim;rewrite ArithmeticUniversalBlocks.block_subst,point_sub. unfold point;cbn beta;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma value e c j:result template e c j=claim e c j.
Proof. unfold result,template;rewrite claim_sub;reflexivity. Qed.
Lemma bounded_template : bounded template.
Proof. unfold template,claim,point;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|].
 apply bounded_imp;[apply fact_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded].
 unfold fields,TagPackets.ready_formula,PassScopes.pair,PassScopes.scoped;repeat first[apply fact_bounded|apply bounded_and|constructor].
Qed.
Lemma read G e c d D t A n (C:derives G(claim e c(tj d D t A)))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d D t A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n])):derives G(packet(e 0)(e 2)(e 3)(e 4)n c).
Proof.
 pose(a:=fun i=>nth i[n;A;t;D;d]Zero).
 assert (bounds:forall i,i<5->derives G(Le(a i)(e 0))).
 { intros [|[|[|[|[|i]]]]] ok;try lia;cbn[a nth];first[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 num)|PacketRows.in_label tree]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 _ _ _ a bounds C)as row.
 rewrite point_sub in row;unfold point in row;cbn beta in row;rewrite !ArithmeticLocalAssignments.assign_up in row.
 exact(imp_elim _ _ _ (imp_elim _ _ _ row (eq_reflexivity _ _)) num).
Qed.

Lemma publish G e c d D t A n (md:derives G(model(e 0)(e 1)(Succ(e 0))))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (P:derives G(packet(e 0)(e 2)(e 3)(e 4)n c)):derives G(claim e c(tj d D t A)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives (?N::?F::?J) _=>pose(m:=fun A (p:derives G A)=>under _ N _ (under _ F _ (ArithmeticBoundedQuantifierBlocks.push 5 (e 0) G A p)));
 pose (eqn:=under _ N _ (here J F));pose (nrow:=here (F::J) N) end.
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eqn)as [hd _].
 pose proof(m _ num)as first;unfold ArithmeticQuantifierBlocks.raise in first;rewrite fact_rename in first.
 pose proof(m _ md)as original;unfold ArithmeticQuantifierBlocks.raise in original;rewrite model_rename in original.
 pose (arg:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ hd (eq_reflexivity _ _) first).
 pose (eqdepth:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ original arg nrow).
 pose proof(m _ P)as formed;unfold ArithmeticQuantifierBlocks.raise in formed;rewrite packet_ren in formed.
 match type of formed with derives ?J(packet ?Q ?H ?V ?S ?k ?r)=>
 pose proof(eq_subst J k (Var 0)(packet(shift_term Q)(shift_term H)(shift_term V)(shift_term S)(Var 0)(shift_term r)))as E end.
 unfold inst in E;rewrite !packet_sub,!instantiate_shift_term in E;exact(E eqdepth formed).
Qed.
Print Assumptions read.
Print Assumptions publish.
