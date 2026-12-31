;;; minimax.el --- Minimax on finite game trees and the counting game to 21 -*- lexical-binding: t; -*-

;; Minimax is the standard algorithm for a finite two-player zero-sum game
;; with perfect information.  A game tree is either a terminal payoff or a
;; turn node with two children: Max chooses at a node marked true and Min at
;; a node marked false.  Minimax evaluates the tree bottom-up, taking the
;; maximum of the children at a Max node and the minimum at a Min node.
;;
;; The central theorem says what that number means:
;;
;;   (minimax-max-can-force)
;;   Max can force a payoff at least K  iff  K <= minimax value
;;
;; and symmetrically for Min:
;;
;;   (minimax-min-can-hold)
;;   Min can force a payoff at most K  iff  minimax value <= K
;;
;; Here "can force" is itself a recursive predicate on the game tree:
;; Max wins an existential choice at its own nodes and must survive every
;; choice of Min, while Min does the opposite.  The two theorems are proved
;; by induction on the game tree, so they hold for every finite tree.
;;
;; As a concrete carrier we solve the counting game to 21 (the take-1-or-2
;; game).  Two players alternately say the next one or two numbers in
;; order, starting at 1; whoever says 21 wins.  Equivalently, a heap holds
;; 21 tokens and each player removes one or two tokens, with the player
;; taking the last token winning.  Minimax assigns -1 to a loss for Max,
;; +1 to a win for Max, and 0 to a draw (the last case does not arise here).
;;
;; The general formula is proved for every K by induction in blocks of
;; three: Max loses exactly when the number of remaining tokens is a
;; multiple of 3, and wins when the remainder is 1 or 2.  The proof is a
;; usual backward-induction strategy: from a multiple of 3 every move
;; leaves 1 or 2 modulo 3, and from 1 or 2 the player can move back to a
;; multiple of 3.  In particular, 21 = 3 * 7 is losing for the first player,
;; so the second player can force the win.  We also record the winning
;; opening at 20: take two tokens (say "1, 2"), leaving 18 to the opponent.

(require 'tel)

;;;; Finite game trees

(tel-type game (or (payoff int) (branch bool game game)))

(defun minimax (g)
  "Return the minimax value of G.
A `payoff' leaf holds the score.  A `branch' node holds true for a Max
turn or nil for a Min turn, then its left and right children."
  (pcase g
    (`(payoff ,v) v)
    (`(branch ,maximizing ,left ,right)
     (if maximizing
         (max (minimax left) (minimax right))
       (min (minimax left) (minimax right))))))
(tel-declare minimax ((g game)) :returns int)

(defun max-can-force (g target)
  "Return whether Max can force a payoff of at least TARGET in G."
  (pcase g
    (`(payoff ,v) (>= v target))
    (`(branch ,maximizing ,left ,right)
     (if maximizing
         (or (max-can-force left target)
             (max-can-force right target))
       (and (max-can-force left target)
            (max-can-force right target))))))
(tel-declare max-can-force ((g game) (target int)) :returns bool)

(defun min-can-hold (g target)
  "Return whether Min can force a payoff of at most TARGET in G."
  (pcase g
    (`(payoff ,v) (<= v target))
    (`(branch ,maximizing ,left ,right)
     (if maximizing
         (and (min-can-hold left target)
              (min-can-hold right target))
       (or (min-can-hold left target)
           (min-can-hold right target))))))
(tel-declare min-can-hold ((g game) (target int)) :returns bool)

;;;; Optimality of minimax

(tel-theorem minimax-max-can-force ((g game) (target int))
  :prop (iff (max-can-force g target) (<= target (minimax g)))
  :by (induction g
        ((payoff v)
         (simp max-can-force minimax))
        ((branch maximizing left right ihl ihr)
         (cases maximizing
           (nil (simp max-can-force minimax)
                (by-cases h (max-can-force left target)
                  (t (simp h)
                     (have hl :from ihl)
                     (have hr :from ihr)
                     (grind))
                  (nil (simp h)
                       (grind))))
           (t (simp max-can-force minimax)
              (by-cases h (max-can-force left target)
                (t (simp h)
                   (have hl :from ihl)
                   (grind))
                (nil (simp h)
                     (have hr :from ihr)
                     (have nl (not (<= target (minimax left))) :by (grind))
                     (grind))))))))

(tel-theorem minimax-min-can-hold ((g game) (target int))
  :prop (iff (min-can-hold g target) (<= (minimax g) target))
  :by (induction g
        ((payoff v)
         (simp min-can-hold minimax))
        ((branch maximizing left right ihl ihr)
         (cases maximizing
           (nil (simp min-can-hold minimax)
                (by-cases h (min-can-hold left target)
                  (t (simp h)
                     (have hl :from ihl)
                     (grind))
                  (nil (simp h)
                       (have nr (not (<= (minimax left) target)) :by (grind))
                       (grind))))
           (t (simp min-can-hold minimax)
              (by-cases h (min-can-hold left target)
                (t (simp h)
                   (have hl :from ihl)
                   (have hr :from ihr)
                   (grind))
                (nil (simp h)
                     (grind))))))))

;; At a Max node an optimal move is one of the two children; at a Min
;; node likewise.  These two facts say that minimax never loses the value
;; of the position when it recommends a move.
(tel-theorem minimax-max-choice ((left game) (right game))
  :prop (or (= (minimax (list 'branch t left right)) (minimax left))
            (= (minimax (list 'branch t left right)) (minimax right)))
  :by ((simp minimax)
       (omega)))

(tel-theorem minimax-min-choice ((left game) (right game))
  :prop (or (= (minimax (list 'branch nil left right)) (minimax left))
            (= (minimax (list 'branch nil left right)) (minimax right)))
  :by ((simp minimax)
       (omega)))

;;;; The counting game to 21

(defun countdown-tree (n maximizing)
  "Build the game tree for the counting game with N numbers left.
MAXIMIZING is true on Max's turn and nil on Min's turn.  A move says one
or two numbers, so it leaves n - 1 or n - 2.  When only one number is
left, saying two is not a legal move; the second child is then the same
as the first, and a duplicated child does not change a maximum or a
minimum.  At n = 0 the player to move has already lost: Max loses at a
Max turn, and Min loses at a Min turn."
  (if (= n 0)
      (list 'payoff (if maximizing -1 1))
    (list 'branch maximizing
          (countdown-tree (- n 1) (not maximizing))
          (countdown-tree (max 0 (- n 2)) (not maximizing)))))
(tel-declare countdown-tree ((n nat) (maximizing bool)) :returns game
  :termination-by n)

(tel-theorem minimax-countdown ((k nat))
  :prop (and (= (minimax (countdown-tree (* 3 k) t)) -1)
             (= (minimax (countdown-tree (* 3 k) nil)) 1)
             (= (minimax (countdown-tree (+ (* 3 k) 1) t)) 1)
             (= (minimax (countdown-tree (+ (* 3 k) 1) nil)) -1)
             (= (minimax (countdown-tree (+ (* 3 k) 2) t)) 1)
             (= (minimax (countdown-tree (+ (* 3 k) 2) nil)) -1))
  :by (induction k
        (zero
         (decide))
        ((succ k ih)
         (obtain (ih0 ih1 ih2 ih3 ih4 ih5) :from ih)
         (have e1 (= (* 3 (+ k 1)) (+ (* 3 k) 3)) :by (omega))
         (have e2 (= (+ (+ (* 3 k) 3) 1) (+ (* 3 k) 4)) :by (omega))
         (have e3 (= (+ (+ (* 3 k) 3) 2) (+ (* 3 k) 5)) :by (omega))
         (rw e1 e2 e3)
         (have h0 (= (minimax (countdown-tree (+ (* 3 k) 3) t)) -1)
           :by ((simp (countdown-tree (+ (* 3 k) 3) t) minimax)
                (grind)))
         (have h1 (= (minimax (countdown-tree (+ (* 3 k) 3) nil)) 1)
           :by ((simp (countdown-tree (+ (* 3 k) 3) nil) minimax)
                (grind)))
         (have h2 (= (minimax (countdown-tree (+ (* 3 k) 4) t)) 1)
           :by ((simp (countdown-tree (+ (* 3 k) 4) t) minimax)
                (grind)))
         (have h3 (= (minimax (countdown-tree (+ (* 3 k) 4) nil)) -1)
           :by ((simp (countdown-tree (+ (* 3 k) 4) nil) minimax)
                (grind)))
         (have h4 (= (minimax (countdown-tree (+ (* 3 k) 5) t)) 1)
           :by ((simp (countdown-tree (+ (* 3 k) 5) t) minimax)
                (grind)))
         (have h5 (= (minimax (countdown-tree (+ (* 3 k) 5) nil)) -1)
           :by ((simp (countdown-tree (+ (* 3 k) 5) nil) minimax)
                (grind)))
         (grind))))

;;;; Consequences for the game to 21

(tel-theorem counting-to-21-is-second-player-win ()
  :prop (= (minimax (countdown-tree 21 t)) -1)
  :by ((have h :from (minimax-countdown 7))
       (grind)))

(tel-theorem second-player-holds-at-21 ()
  :prop (min-can-hold (countdown-tree 21 t) -1)
  :by ((have v :from (counting-to-21-is-second-player-win))
       (have m :from (minimax-min-can-hold (countdown-tree 21 t) -1))
       (rw v :at m)
       (rw m)
       (omega)))

(tel-theorem first-player-cannot-force-draw-at-21 ()
  :prop (not (max-can-force (countdown-tree 21 t) 0))
  :by ((intro h)
       (have m :from (minimax-max-can-force (countdown-tree 21 t) 0))
       (rw m :at h)
       (have v :from (counting-to-21-is-second-player-win))
       (rw v :at h)
       (omega)))

(tel-theorem winning-opening-at-20 ()
  :prop (and (= (minimax (countdown-tree 20 t)) 1)
             (= (minimax (countdown-tree 19 nil)) -1)
             (= (minimax (countdown-tree 18 nil)) 1))
  :by ((have h :from (minimax-countdown 6))
       (grind)))

;;; minimax.el ends here
