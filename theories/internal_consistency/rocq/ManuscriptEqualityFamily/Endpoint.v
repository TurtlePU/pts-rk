(** Dependent rule 14, from the first child's classifier regularity and the
    two children's ordinary endpoint packets. All models and cuts are opened
    internally and the published pair retains the parent proof-height cap. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Physical Install.
From ManuscriptFullCutFunding Require Prior.
From ManuscriptMeasuredCongruence Require Input Board Bank Rows.
From ManuscriptMeasuredRules Require Stronger.
From ManuscriptFormationGraph Require Application ProductRows MeasuredRow RuleGraph.
From ManuscriptFormationOperator Require Carriers Reserve.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation px:=Workspace.price.
Local Abbreviation rn:=rename_term.
Lemma reserve G lo out (floor:le G(it 2442 lo)out):le G(Bank.bill(px(it 153 lo)))out.
Proof.
 eapply transitive;[apply Bank.fees|]. unfold Workspace.price;rewrite <-!ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[|exact floor];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Lemma in_bank G W R lo out a p q S P V H Y g (D:Input.data G W R lo out a p q)
 (raw:derives G(model S P(Succ S)))(dim:derives G(Depth.model V H))(grow:le G lo S)(depth:le G V lo)
 (bill:le G(Bank.bill(px S))out)(form:derives G(MeasuredRow.pack S P V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))p))
 (cut:derives G(row S P Substitute[Zero;a 9;a 5;Y])):derives G(Input.result out a p q).
Proof.
 pose(parts:=Application.family _ _ _ _ _ _ _ _ _ _ _ raw dim form).
 eapply(Board.allocate _ _ _ _ bill);intros J f m e board;rewrite Input.result_ren.
 pose(d:=Input.move _ _ _ _ _ _ _ _ _ _ m D).
 pose proof(m _ parts)as pr;rewrite ProductRows.parts_ren in pr.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht.
 pose proof(m _ cut)as val;rewrite fact_rename in val;cbn [map rename_term]in val.
 eapply(ProductRows.take _ _ _ pr);intros K k w move data;rewrite Input.result_ren.
 pose(site:=Input.move _ _ _ _ _ _ _ _ _ _ move d).
 pose(b:=Board.move _ _ _ _ _ _ move board).
 pose proof(move _ src)as M;rewrite model_rename in M.
 pose proof(move _ ht)as N;rewrite Depth.model_ren in N.
 pose proof(move _ val)as F;rewrite fact_rename in F;cbn [map rename_term]in F.
 refine(Install.from_rows site b M N(move _ (m _ grow))(move _ (m _ depth)) _ data F).
 unfold Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename;apply reflexive.
Qed.
Lemma scope_body G W R a (guard:derives G(Rows.src W R a)):derives G(row W R Scope[Succ(a 2);a 5]).
Proof.
 unfold Rows.src,RuleGraph.guard in guard.
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application_equality make
 ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard.
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ guard)))).
Qed.
Theorem at_formation G W R lo out a p q S V H g (D:Input.data G W R lo out a p q)
 (raw:derives G(model lo S(Succ lo)))(dim:derives G(Depth.model V H))(depth:le G V lo)
 (form:derives G(MeasuredRow.pack lo S V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))p)):
 derives G(Input.result out a p q).
Proof.
 pose(gd:=Input.guard D);pose(old:=Input.raw D);pose(fund:=Input.ticket D).
 pose(su:=Rows.scope_arg _ _ _ _ true gd);pose(sb:=scope_body _ _ _ _ gd).
 assert(arg:ArithmeticProjectedRawInput.scoped G(a 2)(a 9))by(exists W,R;exact(old,su)).
 assert(body:ArithmeticProjectedRawInput.scoped G(Succ(a 2))(a 5))by(exists W,R;exact(old,sb)).
 pose(wl:=and_left _ _ _ fund).
 eapply(ArithmeticProjectedRawInput.observe G lo(a 2)Zero(a 9)(a 5)_ arg body(zero _ _)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 su)wl)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 su)wl)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 sb)wl)).
 intros J f Y move picked;rewrite Input.result_ren.
 destruct picked as [P target val _ _].
 pose(d:=Input.move _ _ _ _ _ _ _ _ _ _ move D).
 pose proof(move _ raw)as M;rewrite model_rename in M.
 pose proof(move _ dim)as N;rewrite Depth.model_ren in N.
 pose proof(move _ form)as C;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,
   ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in C.
 pose(width:=ArithmeticTermTowerBounds.increasing 153 J(rn f lo)).
 pose(chosen:=Carriers.pack _ _ _ _ _ _ _ _ _ _ _ M target N N width(reflexive _ _)C).
 exact(in_bank _ _ _ _ _ _ _ _ _ _ _ _ _ _ d target N width(move _ depth)
  (reserve _ _ _(and_left _ _ _(and_right _ _ _(Input.ticket d))))chosen val).
Qed.
Theorem from_classifier G W R lo out a p q (D:Input.data G W R lo out a p q)
 (classifier:derives G(Reserve.typed lo(a 0)(a 1)(pi(a 4)(a 5))p)):derives G(Input.result out a p q).
Proof.
 eapply(Prior.from_operator _ _ _ _ _ _ _ _ classifier);intros J f mv0 S V H g raw dim depth form.
 rewrite Input.result_ren. exact(at_formation _ _ _ _ _ _ _ _ _ _ _ _ (Input.move _ _ _ _ _ _ _ _ _ _ mv0 D)
   raw dim depth form).
Qed.
Print Assumptions from_classifier.
