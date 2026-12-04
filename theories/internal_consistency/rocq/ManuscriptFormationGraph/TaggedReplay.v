(** Write the typing tree and full tagger row together. The two sorts in
    every original binder record are copied from its old grade registers. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph MeasuredGraft GraftBudget.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags TagInduction TagInductionRules RuleStorage Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallEnvelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation U:=(unary TSort).
Definition instruction k:=match k with sort_case=>RuleGraph.sort|variable_case=>RuleGraph.variable|
 product_case=>RuleGraph.product|lambda_case=>RuleGraph.abstraction|application_case=>RuleGraph.application|
 conversion_case=>RuleGraph.conversion end.
Definition keep k (source fresh:env) i:=match k with
 |product_case=>if Nat.leb 6 i then source i else fresh i
 |lambda_case|conversion_case=>if Nat.leb 7 i then source i else fresh i
 |sort_case=>if Nat.leb 4 i then source i else fresh i
 |_=>fresh i end.
Definition params k (v:env):=match k with sort_case|variable_case=>[v 0;v 1;v 4]
 |product_case|application_case|conversion_case=>[v 0;v 1;v 4;v 5;v 6;v 7]
 |lambda_case=>[v 0;v 1;v 4;v 5;v 6;v 7;v 8] end.
Definition proofs k (ch:env):=map ch(seq 0(kids k)).
Definition registers k v ch d m t u:=TagInductionRules.decorate k
 (TagInduction.registers (RuleGraph.label(instruction k)v)(params k v)(proofs k ch))d m t u.
Definition code k v ch:=RuleGraph.digit(instruction k)v(proofs k ch).
Lemma aligned k v ch d m t u:node k(registers k v ch d m t u)=code k v ch.
Proof.
 unfold registers,code,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node;rewrite TagInductionRules.same_node.
 rewrite TagInduction.literal_node;[destruct k;reflexivity|destruct k;reflexivity|unfold proofs;rewrite length_map,length_seq;reflexivity].
Qed.
(** Both returned terms refer directly to the old encoded grade digits. *)
Definition full k (old fresh:env) d t:=match k with
 |sort_case=>U(old 4)|variable_case=>unary TVar(fresh 4)
 |product_case=>binary TPi(binary TApp(grades(old 6)(old 7))d)t
 |lambda_case=>binary TLam d t|application_case=>binary TApp d t|conversion_case=>d end.
Definition labels k (old fresh:env) m u:=match k with
 |sort_case|product_case=>zero_sort|variable_case=>unary TVar(fresh 4)
 |lambda_case=>binary TLam(grades(old 7)(old 8))u|application_case=>binary TApp m u|conversion_case=>m end.
Lemma full_at k old fresh ch d m t u:
 data k(registers k(keep k old fresh)ch d m t u)=full k old fresh d t.
Proof. destruct k;reflexivity. Qed.
Lemma labels_at k old fresh ch d m t u:
 marks k(registers k(keep k old fresh)ch d m t u)=labels k old fresh m u.
Proof. destruct k;reflexivity. Qed.
Theorem construct G b Q R V H K k old fresh ch h d m t u
 (v:=keep k old fresh)(op:=instruction k)(ps:=proofs k ch)(a:=registers k v ch d m t u)
 (raw:derives G(ArithmeticCheckerFacts.model Q R(Succ Q)))(dim:derives G(Depth.model V H))
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)K))(small:Workspace.small G v b)
 (fee:derives G(Le(Workspace.price b)Q))(space:derives G(GraftBudget.room(Workspace.price b)Q h))
 (depth_space:derives G(Le(Workspace.price Q)V))(hfit:derives G(Le(Succ h)Q))
 (rows:derives G(RuleGraph.guard Q R op v))(checks:derives G(RuleGraph.tests op v))
 (cost:ArithmeticCallEnvelope.field_envelopes G(GraftBudget.budget(Workspace.price b)h)ps)
 (trees:MeasuredGraft.written G Q R ps(RuleGraph.kids op v))
 (depths:forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p(Succ h)))
 (tags:RuleStorage.previous G Q K k a):
 derives G(And(MeasuredGraft.result Q R V H(Workspace.price b)(Succ h)(RuleGraph.label op v)(RuleGraph.key op v)ps)
  (SubjectTags.row(Storage.ceiling Q)K(code k v ch)(full k old fresh d t)(labels k old fresh m u))).
Proof.
 assert(count:length ps=length(RuleGraph.kids op v))by(destruct k;reflexivity).
 pose(g:=RuleGraph.construct G b Q R V H op v h ps raw dim small fee space depth_space hfit rows checks count cost trees depths).
 pose(tr:=and_left _ _ _(and_right _ _ _ g)).
 assert(fit:derives G(Le(node k a)Q)).
 { unfold a;rewrite aligned;exact(Workspace.field _ _ _ _ _ 0 tr). }
 destruct(RuleStorage.seal G Q K k a tagger fit tags)as [tagged pd pm].
 unfold a,v in tagged;rewrite aligned,full_at,labels_at in tagged;exact(and_intro _ _ _ g tagged).
Qed.
Print Assumptions construct.
