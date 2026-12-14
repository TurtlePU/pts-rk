(** The original five-node formation tree for the closed Bottom classifier.
    Every rule, premise, index and grade is literal checker data. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypedSourceTreeViews ArithmeticTreeCodes ArithmeticCheckerRules ArithmeticHornProofs ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticGroundClauseConstruction ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
 ArithmeticFiniteComprehension ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptProbeEntry Require ProbeRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation z:= (nc 0). Local Abbreviation o:=(nc 1). Local Abbreviation one:=(Succ Zero).
Local Abbreviation E:=HeadFacts.empty. Local Abbreviation D:=HeadFacts.probe_types.
Local Abbreviation U:=ProbeRaw.U. Local Abbreviation X:=ProbeRaw.fresh.
Local Abbreviation raw_bottom:=ArithmeticTypedSourceTreeViews.bottom_type.
Definition key k xs:=pair_term(nc k)(codes xs).
Definition node j k xs kids:=pair_term j(pair_term(key k xs)(codes kids)).
Definition j0:=cj z E.
Definition j1:=tj z E U U.
Definition j2:=cj o D.
Definition j3:=tj o D X U.
Definition j4:=tj z E raw_bottom (unary TSort o).
Definition t0:=node j0 0 [] [].
Definition t1:=node j1 2 [z;E;z][t0].
Definition t2:=node j2 1 [z;E;U;z][t1].
Definition t3:=node j3 3 [o;D;z][t2].
Definition proof:=node j4 4 [z;E;U;X;z;z][t1;t3].
Definition line:=(nat*list term*opcode*list term)%type.
Definition at_rule slot locals k args j kids:line:=(slot,locals,Rule,[key k args;j;codes kids]).
Definition at_node j k args kids judgments:line:=(0,[j;key k args;codes kids;codes judgments],Tree,[node j k args kids;j]).
Definition cons_tree t j ts js:line:=(2,[t;codes ts;j;codes js],Children,[codes(t::ts);codes(j::js)]).
Definition lines:list line:=[
 (36,[],Positive,[o;one]);(40,[o;one],Natural,[o;one]);(46,[],Context,[Zero;E]);
 (41,[Zero;z;Zero],Scope,[Zero;U]);(42,[one;z;Zero],Scope,[one;X]);(47,[Zero;E;U],Context,[one;D]);
 at_rule 65 [] 0 [] j0 [];at_rule 67 [z;E;Zero;Zero;z;Zero] 2 [z;E;z] j1 [j0];
 at_rule 66 [z;E;Zero;o;U;z;Zero] 1 [z;E;U;z] j2 [j1];
 at_rule 68 [o;D;one;Zero;z;Zero;U] 3 [o;D;z] j3 [j2];
 at_rule 69 [z;E;Zero;o;U;X;z;z;Zero;Zero;one;o] 4 [z;E;U;X;z;z] j4 [j1;j3];
 (1,[],Children,[codes [];codes []]);at_node j0 0 [] [] [];cons_tree t0 j0 [] [];
 at_node j1 2 [z;E;z][t0][j0];cons_tree t1 j1 [] [];
 at_node j2 1 [z;E;U;z][t1][j1];cons_tree t2 j2 [] [];
 at_node j3 3 [o;D;z][t2][j2];cons_tree t3 j3 [] [];cons_tree t1 j1 [t3][j3];
 at_node j4 4 [z;E;U;X;z;z][t1;t3][j1;j3]].
Definition fee (l:line):=let '(_,vs,op,xs):=l in Add(codes vs)(invoke op xs).
Definition width:=Add ProbeRaw.width (ObserverRows.sum(map fee lines)).
Definition regs (vs:list term) i:=nth i vs Zero.
Local Abbreviation cl k:= (nth k ArithmeticCheckerRules.program tree_node).
Local Abbreviation env k vs:=(ArithmeticLocalAssignments.assign (ArithmeticClauseFormula.local_count (cl k)) (regs vs)).
Local Abbreviation cash G W R t:=(derives G (And(Le(Succ t)(Succ W))(ArithmeticFiniteComprehension.member R t))).
Section Store.
Context G W R (M:derives G(model W R(Succ W)))(room:derives G(Le width W)).
Lemma install i k vs op xs (hit:nth_error lines i=Some(k,vs,op,xs))
 (slot:nth_error ArithmeticCheckerRules.program k=Some(cl k))
 (eh:subst_term(env k vs)(ArithmeticHornProofs.head(cl k))=invoke op xs)
 (guard:derives G(subst_formula(env k vs)(ArithmeticClauseInvariant.tests(cl k))))
 (paid:derives G(ArithmeticClauseInvariant.values(ArithmeticHornInstanceSyntax.predicate R(Succ W))
         (map(subst_term(env k vs))(ArithmeticHornProofs.premises(cl k))))):derives G(fact R(Succ W)op xs).
Proof.
 assert(fit:derives G(Le(fee(k,vs,op,xs))W)).
 { eapply transitive;[|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room]].
   pose proof(ObserverRows.at_sum(map fee lines)i G)as cost.
   assert(e:nth_error(map fee lines)i=Some(fee(k,vs,op,xs)))by(now rewrite nth_error_map,hit).
   apply(nth_error_nth _ _ Zero)in e;rewrite e in cost;exact cost. }
 eapply(ArithmeticGroundClauseConstruction.original_instance G (cl k) k W R (regs vs));[exact slot|exact M| |rewrite eh;apply eq_reflexivity|exact guard|exact paid|].
 - intros n _;eapply transitive;[apply RuleStorage.component|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fit].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fit].
Qed.
End Store.

Definition entry i:=nth i lines (0,[],Tree,[]).
Local Ltac emit i M room:=
 let l:=eval cbv beta iota zeta delta [entry lines at_rule at_node cons_tree nth] in (entry i) in
 lazymatch l with (?slot,?vs,?op,?xs)=>
 let h:=fresh "line" in
 lazymatch type of M with derives ?G (model ?W ?R _)=>assert(h:derives G (fact R (Succ W) op xs)) by
  (eapply(install _ _ _ M room i slot vs op xs eq_refl eq_refl eq_refl);
   [repeat first [apply eq_reflexivity|apply reflexive|apply and_intro]
   |repeat first [apply eq_reflexivity|apply and_intro;
     [rewrite ArithmeticHornInstanceSyntax.predicate_inst;assumption|]]])
 end end.
Definition evidence W R:=And(fact R(Succ W)Tree[proof;j4])(And(fact R(Succ W)Natural[o;one])
 (And(fact R(Succ W)Tree[t1;j1])(fact R(Succ W)Tree[t3;j3]))).
Theorem tree G W R (M:derives G(model W R(Succ W)))(room:derives G(Le width W)):
 derives G(evidence W R).
Proof.
 pose proof(ProbeRaw.construct G W R M (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) room)) as base.
 pose proof(and_left _ _ _ base)as nat0. pose proof(and_right _ _ _ (and_right _ _ _ base))as rem.
 pose proof(and_left _ _ _ rem)as max1. pose proof(and_left _ _ _ (and_right _ _ _ rem))as lookup.
 let rec replay i:=emit i M room; lazymatch i with 21=>idtac|_=>let next:=eval compute in (S i) in replay next end in replay 0.
 unfold evidence;repeat first [assumption|apply and_intro].
Qed.
Print Assumptions tree.
