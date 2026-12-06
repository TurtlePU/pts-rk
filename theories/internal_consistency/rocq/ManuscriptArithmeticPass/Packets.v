(** A pass or link packet contains its row, the count and the two scoped
    output codes in the selected workspace. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticCallArguments ArithmeticClauseRenaming.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition entry V H B T n op pre x y c := And (fact H (Succ V) op (pre++[x;y;c]))
 (And (sc B T n x) (And (sc B T n y) (Le c B))).
Definition packet V H B T n op pre := ArithmeticBoundedQuantifierBlocks.exists_block 3 B
 (entry (up 3 V)(up 3 H)(up 3 B)(up 3 T)(up 3 n) op (map (up 3) pre) (Var 2)(Var 1)(Var 0)).
Lemma entry_sub V H B T n op pre x y c f : subst_formula f (entry V H B T n op pre x y c)=
 entry (st f V)(st f H)(st f B)(st f T)(st f n) op (map (st f) pre) (st f x)(st f y)(st f c).
Proof. unfold entry,sc;cbn [subst_formula];rewrite !fact_subst,map_app;reflexivity. Qed.
Lemma entry_ren V H B T n op pre x y c f : rename_formula f (entry V H B T n op pre x y c)=
 entry (rn f V)(rn f H)(rn f B)(rn f T)(rn f n) op (map (rn f) pre) (rn f x)(rn f y)(rn f c).
Proof. unfold entry,sc;cbn [rename_formula];rewrite !fact_rename,map_app;reflexivity. Qed.
Lemma packet_ren V H B T n op pre f : rename_formula f (packet V H B T n op pre)=
 packet (rn f V)(rn f H)(rn f B)(rn f T)(rn f n) op (map (rn f) pre).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,entry_ren,
 !ArithmeticBoundedClauseSyntax.up_rename,!map_map;f_equal;f_equal;apply map_ext;intro;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma packet_sub V H B T n op pre f : subst_formula f (packet V H B T n op pre)=
 packet (st f V)(st f H)(st f B)(st f T)(st f n) op (map (st f) pre).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,entry_sub,
 !ArithmeticGroundHornSyntax.lifted_up,!map_map;f_equal;f_equal;apply map_ext;intro;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma pack G V H B T n op pre x y c (P:derives G(fact H (Succ V) op (pre++[x;y;c])))
 (X:derives G(sc B T n x))(Y:derives G(sc B T n y))(C:derives G(Le c B)):derives G(packet V H B T n op pre).
Proof.
 pose (a:=fun i=>nth i [c;y;x] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 3 B _ a).
 - intros [|[|[|i]]] lim;[exact C|exact(field _ _ _ _ _ 1 Y)|exact(field _ _ _ _ _ 1 X)|lia].
 - rewrite entry_sub,!ArithmeticLocalAssignments.assign_up,map_map.
   replace (map (fun x=>st (ArithmeticLocalAssignments.assign 3 a) (up 3 x)) pre) with pre
     by (rewrite <-(map_id pre) at 1;apply map_ext;intro; symmetry;apply ArithmeticLocalAssignments.assign_up).
   apply and_intro;[exact P|apply and_intro;[exact X|apply and_intro;assumption]].
Qed.
Definition open_packet G V H B T n op pre Z (P:derives G(packet V H B T n op pre))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f -> forall x y c,
    derives J(fact (rn f H)(Succ (rn f V)) op (map (rn f) pre++[x;y;c]))->
    derives J(sc (rn f B)(rn f T)(rn f n) x)->derives J(sc (rn f B)(rn f T)(rn f n) y)->
    derives J(Le c (rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact P].
 eapply (use _ _ (ArithmeticSourceModelWitnesses.under_block 3 G B _) (Var 2)(Var 1)(Var 0)).
 - eapply and_left,here.
 - eapply and_left,and_right,here.
 - eapply and_left,and_right,and_right,here.
 - do 3 eapply and_right;apply here.
Qed.
Lemma packet_bounded V H B T n op pre : bounded (packet V H B T n op pre).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold entry;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|constructor]]]. Qed.

Lemma pass_retarget G V H B T n d s h s' h'
 (E:derives G(Eq s s'))(F:derives G(Eq h h'))(P:derives G(packet V H B T n Tree [d;s;h])):
 derives G(packet V H B T n Tree [d;s';h']).
Proof.
 eapply (open_packet _ _ _ _ _ _ _ _ _ P);intros J f m x y c row X Y C;rewrite packet_ren.
 eapply pack;[|exact X|exact Y|exact C].
 eapply (ArithmeticCallArguments.facts_equal _ _ _ _ (map (rn f) [d;s;h]++[x;y;c]) _);
 [reflexivity|intros [|[|[|[|[|[|i]]]]]] hi;try apply eq_reflexivity;
 first [exact(m _ E)|exact(m _ F)|cbn in hi;lia]|exact row].
Qed.
