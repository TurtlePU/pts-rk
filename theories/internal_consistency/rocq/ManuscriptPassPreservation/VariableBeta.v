(** Principal variable-body beta at any depth, with the two physical
    substitution outputs and the substituted dependent classifier. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticArgumentPruning ArithmeticLookupViews
 ArithmeticBinaryConstructors ArithmeticTypedVariable ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticShiftCancellation ArithmeticSubstitutionVariableValues.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows GradeInduction HeadFacts.
From ManuscriptArithmeticPass Require Import DegreeProgram BetaRows.
From ManuscriptPassPreservation Require Import Firing VariableContext VariablePremises VariableOutput VariableCertificate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation subst0 W R u b x:=(fact R(Succ W) Substitute [Zero;u;b;x]).
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in pick r].
Record frame:=parameters { width:term; history:term; service:term; raw:term; ceiling:term;
 depth:term; types:term; grades:term; domain:term; domain_grade:term; operand_proof:term;
 operand:term; marks:term; index:term; body_type:term; grade:term; classifier:term; subject:term; labels:term }.
Definition act f p:=parameters (f(width p))(f(history p))(f(service p))(f(raw p))(f(ceiling p))
 (f(depth p))(f(types p))(f(grades p))(f(domain p))(f(domain_grade p))(f(operand_proof p))
 (f(operand p))(f(marks p))(f(index p))(f(body_type p))(f(grade p))(f(classifier p))(f(subject p))(f(labels p)).
Definition environment p:=And (model(service p)(raw p)(Succ(service p)))
 (And (TypingProgram.model(width p)(raw p)(Succ(service p))(history p))
 (And (VariableCertificate.room(width p)(service p)(depth p)(types p)(grades p)(grade p)(ceiling p))
 (And (typed(width p)(history p)(depth p)(types p)(grades p)(operand_proof p)(operand p)(domain p)(domain_grade p))
 (subst0 (service p)(raw p)(operand p)(body_type p)(classifier p))))).
Definition body p:=typed(width p)(history p)(Succ(depth p))(TypingProgram.extend(types p)(domain p))
 (TypingProgram.extend(grades p)(domain_grade p))(proof_of(index p))(var(index p))(body_type p)(grade p).
Definition substitutions p:=BetaRows.outputs(service p)(raw p)(operand p)(var(index p))(marks p)(var(index p))(subject p)(labels p).
Definition entry p c j:=And (typed(width p)(history p)(depth p)(types p)(grades p)c(subject p)(classifier p)(grade p))
 (Or (And (Eq c (operand_proof p))(And (Eq (subject p)(operand p))(Eq (labels p)(marks p))))
     (And (Eq c (proof_of j))(And (Eq (subject p)(var j))(Eq (labels p)(subject p))))).
Definition result p:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (width p) (entry (act (up 2) p)(Var 1)(Var 0)).
Lemma environment_ren p f:rename_formula f(environment p)=environment(act(rn f)p).
Proof. unfold environment,typed;cbn [rename_formula];rewrite model_rename,model_ren,room_ren,!fact_rename;reflexivity. Qed.
Lemma substitutions_ren p f:rename_formula f(substitutions p)=substitutions(act(rn f)p).
Proof. unfold substitutions,BetaRows.outputs,var;cbn [rename_formula];rewrite !raw_ren,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma entry_ren p c j f:rename_formula f(entry p c j)=entry(act(rn f)p)(rn f c)(rn f j).
Proof. unfold entry,typed,var;cbn [rename_formula];rewrite fact_rename,proof_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma entry_sub p c j f:subst_formula f(entry p c j)=entry(act(subst_term f)p)(subst_term f c)(subst_term f j).
Proof. unfold entry,typed,var,proof_of,node;cbn [subst_formula];rewrite fact_subst,!ArithmeticTypedVariable.unary_subst,TypingRows.codes_sub;reflexivity. Qed.
Lemma result_ren p f:rename_formula f(result p)=result(act(rn f)p).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,entry_ren.
 f_equal;f_equal;destruct p;unfold act;cbn [width history service raw ceiling depth types grades domain domain_grade operand_proof operand marks index body_type grade classifier subject labels];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G p c j (J:derives G(Le j(width p)))(P:derives G(entry p c j)):derives G(result p).
Proof.
 pose(a:=fun i:nat=>match i with 0=>j|_=>c end).
 eapply(ArithmeticWitnessAssignments.witnesses G 2 (width p) _ a).
 - intros [|i] _;[exact J|exact(ManuscriptArithmeticPass.Workspace.field _ _ _ _ _ 3 (and_left _ _ _ P))].
 - rewrite entry_sub. replace (act (subst_term (ArithmeticLocalAssignments.assign 2 a))(act (up 2)p)) with p.
   + exact P.
   + destruct p;unfold act;cbn [width history service raw ceiling depth types grades domain domain_grade operand_proof operand marks index body_type grade classifier subject labels];
     rewrite !ArithmeticLocalAssignments.assign_up;reflexivity.
Qed.

Lemma selected G p (E:derives G(environment p))(S:derives G(substitutions p))
 (L:derives G(lookup(width p)(history p)(TypingProgram.extend(grades p)(domain_grade p))Zero(grade p)))
 (N:derives G(fact(raw p)(Succ(service p)) Natural [index p;Zero]))
 (F:derives G(fact(raw p)(Succ(service p)) Shift [Zero;domain p;body_type p])):derives G(result p).
Proof.
 pose proof(ArithmeticSubstitutionVariableValues.selected_value G (service p)(raw p) Zero (operand p)(index p)(subject p) ltac:(pick E) N ltac:(pick S))as x.
 pose proof(ArithmeticSubstitutionVariableValues.selected_value G (service p)(raw p) Zero (marks p)(index p)(labels p) ltac:(pick E) N ltac:(pick S))as y.
 pose proof(VariableContext.head_grade G (width p)(raw p)(Succ(service p))(history p)(grades p)(domain_grade p)(grade p) ltac:(pick E) L)as g.
 pose proof(ArithmeticShiftCancellation.cancel G (service p)(raw p) Zero (operand p)(domain p)(body_type p)(classifier p) ltac:(pick E) F ltac:(pick E))as t.
 apply(pack _ _ (operand_proof p) Zero (ArithmeticOrderDeductions.zero _ _)),and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [depth p;types p;grades p;operand_proof p;operand p;domain p;domain_grade p]);
   [repeat split;try apply eq_reflexivity;first [apply symmetry;assumption|exact tt]|pick E].
 - apply or_left,and_intro;[apply eq_reflexivity|apply and_intro;assumption].
Qed.

Lemma survives G p i j old (E:derives G(environment p))(S:derives G(substitutions p))
 (C:derives G(VariablePremises.wf(width p)(history p)(depth p)(types p)(grades p)))
 (L:derives G(lookup(width p)(history p)(grades p)i(grade p)))
 (N:derives G(fact(raw p)(Succ(service p)) Natural [index p;Succ i]))
 (N':derives G(fact(raw p)(Succ(service p)) Natural [j;i]))
 (F:derives G(fact(raw p)(Succ(service p)) Lookup [types p;i;old]))
 (T:derives G(fact(raw p)(Succ(service p)) Shift [Zero;old;body_type p]))
 (X:derives G(Eq (var j)(subject p))): derives G(result p).
Proof.
 pose proof(ArithmeticShiftCancellation.cancel G (service p)(raw p) Zero (operand p) old (body_type p)(classifier p) ltac:(pick E) T ltac:(pick E))as t.
 pose proof(ArithmeticSubstitutionVariableValues.above_value G (service p)(raw p) Zero (marks p)(index p)i j (labels p)
   ltac:(pick E) N N' (ArithmeticOrderDeductions.zero G i) ltac:(pick S))as y.
 assert(F':derives G(fact(raw p)(Succ(service p)) Lookup [types p;i;classifier p])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [types p;i;old]);[|exact F].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry,t|exact tt]]]. }
 pose proof(VariableCertificate.construct G (width p)(history p)(service p)(raw p)(depth p)(types p)(grades p)
   j i (classifier p)(grade p)(ceiling p) ltac:(pick E) ltac:(pick E) C L N' F')as cert.
 assert(jv:derives G(Le j(width p))).
 { eapply ArithmeticOrderDeductions.transitive;[exact(ManuscriptArithmeticPass.Workspace.field _ _ _ _ _ 0 N')|].
   assert(room0:derives G(VariableCertificate.room(width p)(service p)(depth p)(types p)(grades p)(grade p)(ceiling p))) by (pick E).
   eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ room0)|].
   eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticTermTowerBounds.increasing|pick room0]. }
 apply(pack _ _ (proof_of j) j jv),and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [depth p;types p;grades p;proof_of j;var j;classifier p;grade p]);
   [repeat split;try apply eq_reflexivity;first [exact X|exact tt]|exact cert].
 - apply or_right,and_intro;[apply eq_reflexivity|apply and_intro;[apply symmetry,X|exact(transitivity _ _ _ _ y X)]].
Qed.
Lemma positive G p i old (E:derives G(environment p))(S:derives G(substitutions p))
 (C:derives G(VariablePremises.wf(width p)(history p)(depth p)(types p)(grades p)))
 (L:derives G(lookup(width p)(history p)(TypingProgram.extend(grades p)(domain_grade p))(Succ i)(grade p)))
 (N:derives G(fact(raw p)(Succ(service p)) Natural [index p;Succ i]))
 (F:derives G(fact(raw p)(Succ(service p)) Lookup [types p;i;old]))
 (T:derives G(fact(raw p)(Succ(service p)) Shift [Zero;old;body_type p])): derives G(result p).
Proof.
 pose proof(VariableContext.tail_grade G (width p)(raw p)(Succ(service p))(history p)(grades p)(domain_grade p)i(grade p) ltac:(pick E) L)as g.
 eapply(VariableOutput.predecessor G (service p)(raw p)(operand p)(index p)i(subject p) _ ltac:(pick E) N ltac:(pick S)).
 intros J f m j N' X;rewrite result_ren.
 pose proof(m _ E)as e;rewrite environment_ren in e.
 pose proof(m _ S)as s;rewrite substitutions_ren in s.
 pose proof(m _ C)as c;rewrite wf_ren in c.
 pose proof(m _ g)as g';unfold lookup in g';rewrite fact_rename in g'.
 pose proof(m _ N)as n;rewrite fact_rename in n.
 pose proof(m _ F)as l;rewrite fact_rename in l.
 pose proof(m _ T)as t;rewrite fact_rename in t.
 exact(survives J (act(rn f)p)(rn f i)j(rn f old)e s c g' n N' l t X).
Qed.

Lemma at_index G p i (E:derives G(environment p))(S:derives G(substitutions p))
 (C:derives G(VariablePremises.wf(width p)(history p)(depth p)(types p)(grades p)))
 (L:derives G(lookup(width p)(history p)(TypingProgram.extend(grades p)(domain_grade p))i(grade p)))
 (N:derives G(fact(raw p)(Succ(service p)) Natural [index p;i]))
 (F:derives G(fact(raw p)(Succ(service p)) Lookup [TypingProgram.extend(types p)(domain p);i;body_type p])): derives G(result p).
Proof.
 eapply or_elim;[exact(ArithmeticLookupViews.lookup_view G (service p)(raw p)(types p)(domain p)i(body_type p) ltac:(pick E) F)| |].
 - apply selected;[apply under,E|apply under,S| | |eapply and_right,here].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [TypingProgram.extend(grades p)(domain_grade p);i;grade p]);[|apply under,L].
     split;[apply eq_reflexivity|split;[eapply and_left,here|split;[apply eq_reflexivity|exact tt]]].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [index p;i]);[|apply under,N].
     split;[apply eq_reflexivity|split;[eapply and_left,here|exact tt]].
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   match goal with |-derives (?A::_) _=>pose(m:=fun B (h:derives G B)=>
     ArithmeticSourceModelWitnesses.under_block 2 (ArithmeticLookupViews.successor_view (service p)(raw p)(types p)i(body_type p)::G) (service p) A B (under _ _ _ h)) end.
   pose proof(m _ E)as e;rewrite environment_ren in e.
   pose proof(m _ S)as s;rewrite substitutions_ren in s.
   pose proof(m _ C)as c;rewrite wf_ren in c.
   pose proof(m _ L)as l;unfold lookup,TypingProgram.extend in l;rewrite fact_rename in l;cbn [map] in l;rewrite ArithmeticBinaryConstructors.binary_rename in l.
   pose proof(m _ N)as n;rewrite fact_rename in n.
   unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
   eapply(positive _ _ (Var 0)(Var 1) e s c).
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [TypingProgram.extend(up 2(grades p))(up 2(domain_grade p));up 2 i;up 2(grade p)]);
     [|exact l]. split;[apply eq_reflexivity|split;[eapply and_left,here|split;[apply eq_reflexivity|exact tt]]].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [up 2(index p);up 2 i]);[|exact n].
     split;[apply eq_reflexivity|split;[eapply and_left,here|exact tt]].
   + eapply and_left,and_right,here.
   + eapply and_right,and_right,here.
Qed.

Theorem contract G p (E:derives G(environment p))(B:derives G(body p))(S:derives G(substitutions p)):derives G(result p).
Proof.
 eapply(VariablePremises.variable G (width p)(raw p)(Succ(service p))(history p)(Succ(depth p))
  (TypingProgram.extend(types p)(domain p))(TypingProgram.extend(grades p)(domain_grade p))
  (index p)(body_type p)(grade p) _ ltac:(pick E) B).
 intros J f m i C L N F;rewrite result_ren.
 pose proof(m _ E)as e;rewrite environment_ren in e.
 pose proof(m _ S)as s;rewrite substitutions_ren in s.
 unfold TypingProgram.extend in C,L,F;rewrite !ArithmeticBinaryConstructors.binary_rename in C,L,F.
 apply(at_index _ _ i e s);[|exact L|exact N|exact F].
 eapply VariablePremises.drop_wf;[pick e|exact C].
Qed.
Definition firing p V H d tag:=DegreeProgram.link V H d
 (binary TLam (domain p)(var(index p)))(binary TLam tag (var(index p)))
 (operand p)(marks p)(subject p)(labels p)(Succ Zero).
Theorem from_link G p V H d tag (E:derives G(environment p))(B:derives G(body p))
 (M:derives G(DegreeProgram.table V(service p)(raw p)H))(P:derives G(firing p V H d tag)):derives G(result p).
Proof. apply(contract _ _ E B);eapply Firing.fired;[exact M|exact P]. Qed.
Definition parameters_at:=parameters (Var 22)(Var 21)(Var 20)(Var 19)(Var 18)(Var 17)(Var 16)(Var 15)
 (Var 14)(Var 13)(Var 12)(Var 11)(Var 10)(Var 9)(Var 8)(Var 7)(Var 6)(Var 5)(Var 4).
Definition sentence:=let p:=parameters_at in ArithmeticQuantifierBlocks.alls 23
 (Imp(environment p)(Imp(body p)(Imp(DegreeProgram.table (Var 3)(service p)(raw p)(Var 2))
 (Imp(firing p (Var 3)(Var 2)(Var 1)(Var 0))(result p))))).
Theorem uniform:derives [] sentence.
Proof. do 23 apply all_intro;do 4 apply imp_intro;eapply from_link;[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions uniform.
