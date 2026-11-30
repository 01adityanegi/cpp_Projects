#ifdef __TURBOC__
  #include <iostream.h>
  #include <iomanip.h>
  #include <math.h>
  #include <stdio.h>
  #include <stdlib.h>
  #include <string.h>
  #include <ctype.h>
  #include <float.h>
#else
  #include <iostream>
  #include <iomanip>
  #include <cmath>
  #include <cstdio>
  #include <cstdlib>
  #include <cstring>
  #include <cctype>
  #include <cfloat>
  using namespace std;
#endif

#define PI_VAL 3.14159265358979323846
#define E_VAL  2.71828182845904523536
#define EPS    1e-12
#define MAX_MAT 10
#define MAX_STAT 500
#define MAX_SIEVE 10000
#define BUF_LEN 256

int    g_deg_mode = 1;
double g_memory   = 0.0;
double g_ans      = 0.0;
int    g_prec     = 6;

char   g_expr_buf[BUF_LEN];
int    g_expr_pos = 0;
int    g_expr_err = 0;
char   g_expr_errmsg[128];
int    g_has_x    = 0;
double g_x_val    = 0.0;

double g_matA[MAX_MAT][MAX_MAT];
double g_matB[MAX_MAT][MAX_MAT];
double g_matC[MAX_MAT][MAX_MAT];
double g_aug[MAX_MAT][MAX_MAT * 2];
double g_stat_x[MAX_STAT];
double g_stat_y[MAX_STAT];
char   g_sieve[MAX_SIEVE + 1];
char   g_fx_buf[BUF_LEN];
char   g_line_buf[BUF_LEN];

int my_isnan(double x) {
    return (x != x) ? 1 : 0;
}

int my_isinf(double x) {
    if (my_isnan(x)) return 0;
    return (x > DBL_MAX || x < -DBL_MAX) ? 1 : 0;
}

double my_cbrt(double x) {
    if (x == 0.0) return 0.0;
    if (x < 0.0) return -pow(-x, 1.0 / 3.0);
    return pow(x, 1.0 / 3.0);
}

double my_round(double x) {
    if (x >= 0.0) return floor(x + 0.5);
    return ceil(x - 0.5);
}

double my_log2(double x) {
    return log(x) / log(2.0);
}

double my_asinh(double x) {
    return log(x + sqrt(x * x + 1.0));
}

double my_acosh(double x) {
    return log(x + sqrt(x * x - 1.0));
}

double my_atanh(double x) {
    return 0.5 * log((1.0 + x) / (1.0 - x));
}

double to_rad(double angle) {
    return g_deg_mode ? (angle * PI_VAL / 180.0) : angle;
}

double from_rad(double rad) {
    return g_deg_mode ? (rad * 180.0 / PI_VAL) : rad;
}

double clean_zero(double x) {
    if (fabs(x) < 1e-13) return 0.0;
    return x;
}

void print_num(double val) {
    val = clean_zero(val);
    cout.setf(ios::fixed, ios::floatfield);
    cout << setprecision(g_prec) << val;
}

void print_line_sep(void) {
    cout << "------------------------------------------------------------\n";
}

void read_line(const char *prompt, char *out, int maxlen) {
    int len;
    int ch;
    cout << prompt;
    if (!cin.getline(out, maxlen)) {
        cin.clear();
        while ((ch = cin.get()) != '\n' && ch != EOF) {

        }
        out[0] = '\0';
        return;
    }
    len = (int)strlen(out);
    while (len > 0 && (out[len - 1] == '\r' || out[len - 1] == '\n' ||
                       out[len - 1] == ' '  || out[len - 1] == '\t')) {
        out[len - 1] = '\0';
        len--;
    }
}

void press_enter(void) {
    char dummy[16];
    read_line("\nPress Enter to continue...", dummy, 16);
}

int str_eq_ci(const char *a, const char *b) {
    int i;
    i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (tolower((unsigned char)a[i]) != tolower((unsigned char)b[i])) {
            return 0;
        }
        i++;
    }
    return (a[i] == '\0' && b[i] == '\0') ? 1 : 0;
}

double parse_expr(void);

void set_parse_err(const char *msg) {
    if (!g_expr_err) {
        g_expr_err = 1;
        strncpy(g_expr_errmsg, msg, 127);
        g_expr_errmsg[127] = '\0';
    }
}

void skip_ws(void) {
    while (g_expr_buf[g_expr_pos] == ' ' || g_expr_buf[g_expr_pos] == '\t') {
        g_expr_pos++;
    }
}

double calc_factorial_d(double n_val) {
    int n;
    int i;
    double res;
    if (n_val < 0.0 || fabs(n_val - my_round(n_val)) > 1e-9) {
        set_parse_err("Factorial requires a non-negative integer.");
        return 0.0;
    }
    if (n_val > 170.0) {
        set_parse_err("Factorial overflow (n > 170).");
        return 0.0;
    }
    n = (int)my_round(n_val);
    res = 1.0;
    for (i = 2; i <= n; i++) {
        res *= (double)i;
    }
    return res;
}

double eval_func(const char *name, double arg) {
    double c;
    double s;
    double t;
    if (str_eq_ci(name, "sin"))  return sin(to_rad(arg));
    if (str_eq_ci(name, "cos"))  return cos(to_rad(arg));
    if (str_eq_ci(name, "tan")) {
        c = cos(to_rad(arg));
        if (fabs(c) < 1e-12) { set_parse_err("tan domain error (cos is 0)."); return 0.0; }
        return tan(to_rad(arg));
    }
    if (str_eq_ci(name, "sec")) {
        c = cos(to_rad(arg));
        if (fabs(c) < 1e-12) { set_parse_err("sec domain error (cos is 0)."); return 0.0; }
        return 1.0 / c;
    }
    if (str_eq_ci(name, "csc")) {
        s = sin(to_rad(arg));
        if (fabs(s) < 1e-12) { set_parse_err("csc domain error (sin is 0)."); return 0.0; }
        return 1.0 / s;
    }
    if (str_eq_ci(name, "cot")) {
        t = tan(to_rad(arg));
        c = cos(to_rad(arg));
        s = sin(to_rad(arg));
        if (fabs(s) < 1e-12) { set_parse_err("cot domain error (sin is 0)."); return 0.0; }
        if (fabs(c) < 1e-12) return 0.0;
        return 1.0 / t;
    }
    if (str_eq_ci(name, "asin")) {
        if (arg < -1.0 || arg > 1.0) { set_parse_err("asin domain error ([-1, 1])."); return 0.0; }
        return from_rad(asin(arg));
    }
    if (str_eq_ci(name, "acos")) {
        if (arg < -1.0 || arg > 1.0) { set_parse_err("acos domain error ([-1, 1])."); return 0.0; }
        return from_rad(acos(arg));
    }
    if (str_eq_ci(name, "atan")) return from_rad(atan(arg));
    if (str_eq_ci(name, "sinh")) return sinh(arg);
    if (str_eq_ci(name, "cosh")) return cosh(arg);
    if (str_eq_ci(name, "tanh")) return tanh(arg);
    if (str_eq_ci(name, "sqrt")) {
        if (arg < 0.0) { set_parse_err("sqrt domain error (negative input)."); return 0.0; }
        return sqrt(arg);
    }
    if (str_eq_ci(name, "cbrt")) return my_cbrt(arg);
    if (str_eq_ci(name, "ln")) {
        if (arg <= 0.0) { set_parse_err("ln domain error (input <= 0)."); return 0.0; }
        return log(arg);
    }
    if (str_eq_ci(name, "log")) {
        if (arg <= 0.0) { set_parse_err("log10 domain error (input <= 0)."); return 0.0; }
        return log10(arg);
    }
    if (str_eq_ci(name, "log2")) {
        if (arg <= 0.0) { set_parse_err("log2 domain error (input <= 0)."); return 0.0; }
        return my_log2(arg);
    }
    if (str_eq_ci(name, "exp")) {
        if (arg > 709.0) { set_parse_err("exp overflow."); return 0.0; }
        return exp(arg);
    }
    if (str_eq_ci(name, "abs"))   return fabs(arg);
    if (str_eq_ci(name, "floor")) return floor(arg);
    if (str_eq_ci(name, "ceil"))  return ceil(arg);
    if (str_eq_ci(name, "round")) return my_round(arg);
    if (str_eq_ci(name, "fact"))  return calc_factorial_d(arg);

    set_parse_err("Unknown function name.");
    return 0.0;
}

double parse_primary(void) {
    double val;
    char *endp;
    char ident[32];
    int idx;
    double arg;

    skip_ws();
    if (g_expr_err) return 0.0;

    if (g_expr_buf[g_expr_pos] == '(') {
        g_expr_pos++;
        val = parse_expr();
        skip_ws();
        if (g_expr_buf[g_expr_pos] != ')') {
            set_parse_err("Missing closing ')'.");
            return 0.0;
        }
        g_expr_pos++;
        return val;
    }

    if (isdigit((unsigned char)g_expr_buf[g_expr_pos]) ||
        g_expr_buf[g_expr_pos] == '.') {
        val = strtod(&g_expr_buf[g_expr_pos], &endp);
        if (endp == &g_expr_buf[g_expr_pos]) {
            set_parse_err("Invalid number format.");
            return 0.0;
        }
        g_expr_pos = (int)(endp - g_expr_buf);
        return val;
    }

    if (isalpha((unsigned char)g_expr_buf[g_expr_pos])) {
        idx = 0;
        while ((isalnum((unsigned char)g_expr_buf[g_expr_pos]) ||
                g_expr_buf[g_expr_pos] == '_') && idx < 30) {
            ident[idx++] = g_expr_buf[g_expr_pos++];
        }
        ident[idx] = '\0';
        skip_ws();

        if (g_expr_buf[g_expr_pos] == '(') {
            g_expr_pos++;
            arg = parse_expr();
            skip_ws();
            if (g_expr_buf[g_expr_pos] != ')') {
                set_parse_err("Missing ')' after function argument.");
                return 0.0;
            }
            g_expr_pos++;
            return eval_func(ident, arg);
        }

        if (str_eq_ci(ident, "pi"))  return PI_VAL;
        if (str_eq_ci(ident, "e"))   return E_VAL;
        if (str_eq_ci(ident, "ans")) return g_ans;
        if (str_eq_ci(ident, "mem")) return g_memory;
        if (g_has_x && str_eq_ci(ident, "x")) return g_x_val;

        set_parse_err("Unknown identifier or missing '(' for function.");
        return 0.0;
    }

    set_parse_err("Unexpected character or empty expression.");
    return 0.0;
}

double parse_postfix(void) {
    double val;
    val = parse_primary();
    while (!g_expr_err) {
        skip_ws();
        if (g_expr_buf[g_expr_pos] == '!') {
            g_expr_pos++;
            val = calc_factorial_d(val);
        } else {
            break;
        }
    }
    return val;
}

double parse_unary(void) {
    skip_ws();
    if (g_expr_buf[g_expr_pos] == '-') {
        g_expr_pos++;
        return -parse_unary();
    }
    if (g_expr_buf[g_expr_pos] == '+') {
        g_expr_pos++;
        return parse_unary();
    }
    return parse_postfix();
}

double parse_power(void) {
    double base;
    double ex;
    double res;
    base = parse_unary();
    skip_ws();
    if (!g_expr_err && g_expr_buf[g_expr_pos] == '^') {
        g_expr_pos++;
        ex = parse_power();
        if (g_expr_err) return 0.0;
        if (base == 0.0 && ex < 0.0) {
            set_parse_err("0 raised to negative power.");
            return 0.0;
        }
        if (base < 0.0 && fabs(ex - my_round(ex)) > 1e-9) {
            set_parse_err("Negative base with fractional exponent.");
            return 0.0;
        }
        res = pow(base, ex);
        if (my_isnan(res) || my_isinf(res)) {
            set_parse_err("Power overflow or domain error.");
            return 0.0;
        }
        return res;
    }
    return base;
}

double parse_term(void) {
    double left;
    double right;
    char op;
    left = parse_power();
    while (!g_expr_err) {
        skip_ws();
        op = g_expr_buf[g_expr_pos];
        if (op == '*' || op == '/' || op == '%') {
            g_expr_pos++;
            right = parse_power();
            if (g_expr_err) return 0.0;
            if (op == '*') {
                left *= right;
            } else if (op == '/') {
                if (fabs(right) < EPS) {
                    set_parse_err("Division by zero.");
                    return 0.0;
                }
                left /= right;
            } else {
                if (fabs(right) < EPS) {
                    set_parse_err("Modulo by zero.");
                    return 0.0;
                }
                left = fmod(left, right);
            }
            if (my_isnan(left) || my_isinf(left)) {
                set_parse_err("Arithmetic overflow.");
                return 0.0;
            }
        } else {
            break;
        }
    }
    return left;
}

double parse_expr(void) {
    double left;
    double right;
    char op;
    left = parse_term();
    while (!g_expr_err) {
        skip_ws();
        op = g_expr_buf[g_expr_pos];
        if (op == '+' || op == '-') {
            g_expr_pos++;
            right = parse_term();
            if (g_expr_err) return 0.0;
            if (op == '+') left += right;
            else left -= right;
            if (my_isnan(left) || my_isinf(left)) {
                set_parse_err("Arithmetic overflow.");
                return 0.0;
            }
        } else {
            break;
        }
    }
    return left;
}

int eval_expression(const char *str, double *out_val, int allow_x, double x_val) {
    double res;
    strncpy(g_expr_buf, str, BUF_LEN - 1);
    g_expr_buf[BUF_LEN - 1] = '\0';
    g_expr_pos = 0;
    g_expr_err = 0;
    g_expr_errmsg[0] = '\0';
    g_has_x = allow_x;
    g_x_val = x_val;

    res = parse_expr();
    skip_ws();
    if (!g_expr_err && g_expr_buf[g_expr_pos] != '\0') {
        set_parse_err("Unexpected trailing characters.");
    }
    if (g_expr_err) {
        return 0;
    }
    if (my_isnan(res) || my_isinf(res)) {
        set_parse_err("Result is undefined or infinite.");
        return 0;
    }
    *out_val = res;
    return 1;
}

double read_double_expr(const char *prompt) {
    double val;
    while (1) {
        read_line(prompt, g_line_buf, BUF_LEN);
        if (g_line_buf[0] == '\0') {
            cout << "Error: Empty input. Please enter a number or expression.\n";
            continue;
        }
        if (eval_expression(g_line_buf, &val, 0, 0.0)) {
            return val;
        }
        cout << "Error: " << g_expr_errmsg << "\n";
    }
}

int read_int_range(const char *prompt, int min_v, int max_v) {
    double val;
    int iv;
    while (1) {
        val = read_double_expr(prompt);
        if (fabs(val - my_round(val)) > 1e-6) {
            cout << "Error: Please enter an integer.\n";
            continue;
        }
        iv = (int)my_round(val);
        if (iv < min_v || iv > max_v) {
            cout << "Error: Value must be between " << min_v
                 << " and " << max_v << ".\n";
            continue;
        }
        return iv;
    }
}

void feat_basic_arithmetic(void) {
    int choice;
    double a;
    double b;
    double res;
    int ok;

    while (1) {
        print_line_sep();
        cout << "1. BASIC ARITHMETIC\n";
        print_line_sep();
        cout << " 1) Addition (a + b)         8) Square root (sqrt(a))\n";
        cout << " 2) Subtraction (a - b)      9) Cube root (cbrt(a))\n";
        cout << " 3) Multiplication (a * b)  10) nth root (a^(1/n))\n";
        cout << " 4) Division (a / b)        11) Absolute value (|a|)\n";
        cout << " 5) Modulus (a % b)         12) Reciprocal (1 / a)\n";
        cout << " 6) Power (a ^ b)           13) Percent-of (a% of b)\n";
        cout << " 7) Square (a^2)             0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 13);
        if (choice == 0) return;

        ok = 1;
        res = 0.0;
        if (choice >= 1 && choice <= 6) {
            a = read_double_expr("Enter a: ");
            b = read_double_expr("Enter b: ");
            if (choice == 1) res = a + b;
            else if (choice == 2) res = a - b;
            else if (choice == 3) res = a * b;
            else if (choice == 4) {
                if (fabs(b) < EPS) { cout << "Error: Division by zero.\n"; ok = 0; }
                else res = a / b;
            } else if (choice == 5) {
                if (fabs(b) < EPS) { cout << "Error: Modulus by zero.\n"; ok = 0; }
                else res = fmod(a, b);
            } else {
                if (a == 0.0 && b < 0.0) { cout << "Error: 0 to negative power.\n"; ok = 0; }
                else if (a < 0.0 && fabs(b - my_round(b)) > 1e-9) {
                    cout << "Error: Negative base with fractional exponent.\n"; ok = 0;
                } else {
                    res = pow(a, b);
                    if (my_isnan(res) || my_isinf(res)) { cout << "Error: Overflow.\n"; ok = 0; }
                }
            }
        } else if (choice == 7) {
            a = read_double_expr("Enter a: ");
            res = a * a;
        } else if (choice == 8) {
            a = read_double_expr("Enter a: ");
            if (a < 0.0) { cout << "Error: Negative sqrt.\n"; ok = 0; }
            else res = sqrt(a);
        } else if (choice == 9) {
            a = read_double_expr("Enter a: ");
            res = my_cbrt(a);
        } else if (choice == 10) {
            a = read_double_expr("Enter radicand a: ");
            b = read_double_expr("Enter root index n: ");
            if (fabs(b) < EPS) { cout << "Error: Root index cannot be 0.\n"; ok = 0; }
            else if (a < 0.0) {
                if (fabs(b - my_round(b)) < 1e-9 && ((long)my_round(b)) % 2 != 0) {
                    res = -pow(-a, 1.0 / b);
                } else {
                    cout << "Error: Even/fractional root of negative number.\n"; ok = 0;
                }
            } else {
                res = pow(a, 1.0 / b);
            }
        } else if (choice == 11) {
            a = read_double_expr("Enter a: ");
            res = fabs(a);
        } else if (choice == 12) {
            a = read_double_expr("Enter a: ");
            if (fabs(a) < EPS) { cout << "Error: Division by zero.\n"; ok = 0; }
            else res = 1.0 / a;
        } else if (choice == 13) {
            a = read_double_expr("Enter percentage (a): ");
            b = read_double_expr("Enter base value (b): ");
            res = (a / 100.0) * b;
        }

        if (ok) {
            g_ans = res;
            cout << "Result = ";
            print_num(res);
            cout << "\n";
        }
    }
}

void feat_expression_eval(void) {
    double val;
    print_line_sep();
    cout << "2. EXPRESSION EVALUATOR\n";
    print_line_sep();
    cout << "Operators: + - * / % ^ !   Brackets: ( )\n";
    cout << "Constants: pi, e, ans, mem\n";
    cout << "Functions: sin, cos, tan, sec, csc, cot, asin, acos, atan,\n";
    cout << "           sinh, cosh, tanh, sqrt, cbrt, ln, log, log2,\n";
    cout << "           exp, abs, floor, ceil, round, fact\n";
    cout << "Type 'back' to return to Main Menu.\n";

    while (1) {
        read_line("\nExpr> ", g_line_buf, BUF_LEN);
        if (str_eq_ci(g_line_buf, "back") || str_eq_ci(g_line_buf, "exit") ||
            str_eq_ci(g_line_buf, "0")) {
            return;
        }
        if (g_line_buf[0] == '\0') continue;
        if (eval_expression(g_line_buf, &val, 0, 0.0)) {
            g_ans = val;
            cout << "  = ";
            print_num(val);
            cout << "\n";
        } else {
            cout << "Error: " << g_expr_errmsg << "\n";
        }
    }
}

void feat_trigonometry(void) {
    int choice;
    int sub;
    double x;
    double res;
    double a;
    double b;
    double c;
    double A;
    double B;
    int ok;

    while (1) {
        print_line_sep();
        cout << "3. TRIGONOMETRY (Mode: " << (g_deg_mode ? "DEG" : "RAD") << ")\n";
        print_line_sep();
        cout << " 1) sin, cos, tan            7) sinh, cosh, tanh\n";
        cout << " 2) sec, csc, cot            8) asinh, acosh, atanh\n";
        cout << " 3) asin, acos, atan         9) Deg <-> Rad conversion\n";
        cout << " 4) asec, acsc, acot        10) Right-triangle solver\n";
        cout << " 5) All 6 trig at once       0) Back to Main Menu\n";
        cout << " 6) Toggle Deg/Rad\n";
        choice = read_int_range("Choice: ", 0, 10);
        if (choice == 0) return;

        if (choice == 6) {
            g_deg_mode = !g_deg_mode;
            cout << "Mode switched to " << (g_deg_mode ? "DEGREES" : "RADIANS") << ".\n";
            continue;
        }

        if (choice == 1 || choice == 2 || choice == 5) {
            x = read_double_expr("Enter angle: ");
            if (choice == 1) {
                cout << "sin = "; print_num(sin(to_rad(x))); cout << "\n";
                cout << "cos = "; print_num(cos(to_rad(x))); cout << "\n";
                if (fabs(cos(to_rad(x))) < 1e-12) cout << "tan = undefined\n";
                else { cout << "tan = "; print_num(tan(to_rad(x))); cout << "\n"; }
                g_ans = sin(to_rad(x));
            } else if (choice == 2) {
                if (fabs(cos(to_rad(x))) < 1e-12) cout << "sec = undefined\n";
                else { cout << "sec = "; print_num(1.0 / cos(to_rad(x))); cout << "\n"; }
                if (fabs(sin(to_rad(x))) < 1e-12) cout << "csc = undefined\n";
                else { cout << "csc = "; print_num(1.0 / sin(to_rad(x))); cout << "\n"; }
                if (fabs(sin(to_rad(x))) < 1e-12) cout << "cot = undefined\n";
                else { cout << "cot = "; print_num(cos(to_rad(x)) / sin(to_rad(x))); cout << "\n"; }
            } else {
                cout << "sin = "; print_num(sin(to_rad(x))); cout << "\n";
                cout << "cos = "; print_num(cos(to_rad(x))); cout << "\n";
                if (fabs(cos(to_rad(x))) < 1e-12) cout << "tan = undefined, sec = undefined\n";
                else {
                    cout << "tan = "; print_num(tan(to_rad(x)));
                    cout << ", sec = "; print_num(1.0 / cos(to_rad(x))); cout << "\n";
                }
                if (fabs(sin(to_rad(x))) < 1e-12) cout << "csc = undefined, cot = undefined\n";
                else {
                    cout << "csc = "; print_num(1.0 / sin(to_rad(x)));
                    cout << ", cot = "; print_num(cos(to_rad(x)) / sin(to_rad(x))); cout << "\n";
                }
                g_ans = sin(to_rad(x));
            }
        } else if (choice == 3) {
            x = read_double_expr("Enter value x: ");
            if (x >= -1.0 && x <= 1.0) {
                cout << "asin = "; print_num(from_rad(asin(x))); cout << "\n";
                cout << "acos = "; print_num(from_rad(acos(x))); cout << "\n";
            } else {
                cout << "asin/acos undefined (|x| > 1)\n";
            }
            res = from_rad(atan(x));
            cout << "atan = "; print_num(res); cout << "\n";
            g_ans = res;
        } else if (choice == 4) {
            x = read_double_expr("Enter value x: ");
            if (fabs(x) >= 1.0) {
                cout << "asec = "; print_num(from_rad(acos(1.0 / x))); cout << "\n";
                cout << "acsc = "; print_num(from_rad(asin(1.0 / x))); cout << "\n";
            } else {
                cout << "asec/acsc undefined (|x| < 1)\n";
            }
            res = from_rad((fabs(x) < EPS) ? (PI_VAL / 2.0) : atan(1.0 / x));
            if (x < 0.0) res += (g_deg_mode ? 180.0 : PI_VAL);
            cout << "acot = "; print_num(res); cout << "\n";
            g_ans = res;
        } else if (choice == 7) {
            x = read_double_expr("Enter x: ");
            cout << "sinh = "; print_num(sinh(x)); cout << "\n";
            cout << "cosh = "; print_num(cosh(x)); cout << "\n";
            cout << "tanh = "; print_num(tanh(x)); cout << "\n";
            g_ans = sinh(x);
        } else if (choice == 8) {
            x = read_double_expr("Enter x: ");
            cout << "asinh = "; print_num(my_asinh(x)); cout << "\n";
            if (x >= 1.0) { cout << "acosh = "; print_num(my_acosh(x)); cout << "\n"; }
            else cout << "acosh undefined (x < 1)\n";
            if (x > -1.0 && x < 1.0) { cout << "atanh = "; print_num(my_atanh(x)); cout << "\n"; }
            else cout << "atanh undefined (|x| >= 1)\n";
            g_ans = my_asinh(x);
        } else if (choice == 9) {
            sub = read_int_range("1) Deg -> Rad  2) Rad -> Deg: ", 1, 2);
            x = read_double_expr("Enter angle: ");
            if (sub == 1) res = x * PI_VAL / 180.0;
            else res = x * 180.0 / PI_VAL;
            g_ans = res;
            cout << "Converted = "; print_num(res); cout << "\n";
        } else if (choice == 10) {
            cout << "Right Triangle Solver (legs a, b; hypotenuse c; angles A, B; C=90 deg)\n";
            cout << " 1) Given two legs (a, b)\n";
            cout << " 2) Given leg (a) and hypotenuse (c)\n";
            cout << " 3) Given leg (a) and opposite angle (A in deg)\n";
            cout << " 4) Given hypotenuse (c) and angle (A in deg)\n";
            sub = read_int_range("Case: ", 1, 4);
            ok = 1;
            a = b = c = A = B = 0.0;
            if (sub == 1) {
                a = read_double_expr("Enter leg a: ");
                b = read_double_expr("Enter leg b: ");
                if (a <= 0.0 || b <= 0.0) { cout << "Error: Sides must be > 0.\n"; ok = 0; }
                else {
                    c = sqrt(a * a + b * b);
                    A = atan2(a, b) * 180.0 / PI_VAL;
                    B = 90.0 - A;
                }
            } else if (sub == 2) {
                a = read_double_expr("Enter leg a: ");
                c = read_double_expr("Enter hypotenuse c: ");
                if (a <= 0.0 || c <= a) { cout << "Error: Need 0 < a < c.\n"; ok = 0; }
                else {
                    b = sqrt(c * c - a * a);
                    A = asin(a / c) * 180.0 / PI_VAL;
                    B = 90.0 - A;
                }
            } else if (sub == 3) {
                a = read_double_expr("Enter leg a: ");
                A = read_double_expr("Enter angle A (degrees, 0 < A < 90): ");
                if (a <= 0.0 || A <= 0.0 || A >= 90.0) { cout << "Error: Invalid inputs.\n"; ok = 0; }
                else {
                    B = 90.0 - A;
                    c = a / sin(A * PI_VAL / 180.0);
                    b = a / tan(A * PI_VAL / 180.0);
                }
            } else {
                c = read_double_expr("Enter hypotenuse c: ");
                A = read_double_expr("Enter angle A (degrees, 0 < A < 90): ");
                if (c <= 0.0 || A <= 0.0 || A >= 90.0) { cout << "Error: Invalid inputs.\n"; ok = 0; }
                else {
                    B = 90.0 - A;
                    a = c * sin(A * PI_VAL / 180.0);
                    b = c * cos(A * PI_VAL / 180.0);
                }
            }
            if (ok) {
                cout << "a = "; print_num(a); cout << ", b = "; print_num(b);
                cout << ", c = "; print_num(c); cout << "\n";
                cout << "A = "; print_num(A); cout << " deg, B = "; print_num(B);
                cout << " deg, C = 90 deg\n";
                cout << "Area = "; print_num(0.5 * a * b);
                cout << ", Perimeter = "; print_num(a + b + c); cout << "\n";
                g_ans = c;
            }
        }
    }
}

void feat_logs_exp(void) {
    int choice;
    double x;
    double base;
    double res;
    int ok;

    while (1) {
        print_line_sep();
        cout << "4. LOGARITHMS AND EXPONENTIALS\n";
        print_line_sep();
        cout << " 1) Natural log ln(x)        5) e^x\n";
        cout << " 2) Common log log10(x)      6) 10^x\n";
        cout << " 3) Binary log log2(x)       7) a^b\n";
        cout << " 4) Log base b: log_b(x)     0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 7);
        if (choice == 0) return;

        ok = 1;
        res = 0.0;
        if (choice >= 1 && choice <= 3) {
            x = read_double_expr("Enter x (> 0): ");
            if (x <= 0.0) { cout << "Error: Domain error (x <= 0).\n"; ok = 0; }
            else if (choice == 1) res = log(x);
            else if (choice == 2) res = log10(x);
            else res = my_log2(x);
        } else if (choice == 4) {
            base = read_double_expr("Enter base b (> 0, != 1): ");
            x = read_double_expr("Enter x (> 0): ");
            if (base <= 0.0 || fabs(base - 1.0) < EPS || x <= 0.0) {
                cout << "Error: Invalid base or x.\n"; ok = 0;
            } else {
                res = log(x) / log(base);
            }
        } else if (choice == 5) {
            x = read_double_expr("Enter x: ");
            if (x > 709.0) { cout << "Error: Overflow.\n"; ok = 0; }
            else res = exp(x);
        } else if (choice == 6) {
            x = read_double_expr("Enter x: ");
            if (x > 308.0) { cout << "Error: Overflow.\n"; ok = 0; }
            else res = pow(10.0, x);
        } else {
            base = read_double_expr("Enter base a: ");
            x = read_double_expr("Enter exponent b: ");
            if (base == 0.0 && x < 0.0) { cout << "Error: 0 to negative power.\n"; ok = 0; }
            else if (base < 0.0 && fabs(x - my_round(x)) > 1e-9) {
                cout << "Error: Negative base with fractional exponent.\n"; ok = 0;
            } else {
                res = pow(base, x);
                if (my_isnan(res) || my_isinf(res)) { cout << "Error: Overflow.\n"; ok = 0; }
            }
        }

        if (ok) {
            g_ans = res;
            cout << "Result = "; print_num(res); cout << "\n";
        }
    }
}

double comb_nCr(int n, int r) {
    int i;
    double res;
    if (r < 0 || r > n) return 0.0;
    if (r > n - r) r = n - r;
    res = 1.0;
    for (i = 1; i <= r; i++) {
        res = res * (double)(n - r + i) / (double)i;
    }
    return my_round(res);
}

double comb_nPr(int n, int r) {
    int i;
    double res;
    if (r < 0 || r > n) return 0.0;
    res = 1.0;
    for (i = 0; i < r; i++) {
        res *= (double)(n - i);
    }
    return res;
}

void feat_combinatorics(void) {
    int choice;
    int n;
    int r;
    int k;
    int i;
    double p;
    double res;
    double sum;
    double d0;
    double d1;
    double d2;

    while (1) {
        print_line_sep();
        cout << "5. COMBINATORICS AND PROBABILITY\n";
        print_line_sep();
        cout << " 1) Factorial (n!)           5) Binomial P(X <= k)\n";
        cout << " 2) Permutations (nPr)       6) Multiset comb C(n+r-1, r)\n";
        cout << " 3) Combinations (nCr)       7) Derangements (!n)\n";
        cout << " 4) Binomial P(X = k)        8) Catalan number (C_n)\n";
        cout << " 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 8);
        if (choice == 0) return;

        res = 0.0;
        if (choice == 1) {
            n = read_int_range("Enter n (0..170): ", 0, 170);
            res = calc_factorial_d((double)n);
        } else if (choice == 2) {
            n = read_int_range("Enter n (0..170): ", 0, 170);
            r = read_int_range("Enter r (0..n): ", 0, n);
            res = comb_nPr(n, r);
        } else if (choice == 3) {
            n = read_int_range("Enter n (0..1000): ", 0, 1000);
            r = read_int_range("Enter r (0..n): ", 0, n);
            res = comb_nCr(n, r);
        } else if (choice == 4 || choice == 5) {
            n = read_int_range("Enter trials n (1..500): ", 1, 500);
            p = read_double_expr("Enter success probability p (0..1): ");
            if (p < 0.0 || p > 1.0) {
                cout << "Error: p must be in [0, 1].\n";
                continue;
            }
            k = read_int_range("Enter k (0..n): ", 0, n);
            if (choice == 4) {
                res = comb_nCr(n, k) * pow(p, (double)k) * pow(1.0 - p, (double)(n - k));
            } else {
                sum = 0.0;
                for (i = 0; i <= k; i++) {
                    sum += comb_nCr(n, i) * pow(p, (double)i) * pow(1.0 - p, (double)(n - i));
                }
                res = sum;
            }
        } else if (choice == 6) {
            n = read_int_range("Enter types n (1..500): ", 1, 500);
            r = read_int_range("Enter items r (0..500): ", 0, 500);
            res = comb_nCr(n + r - 1, r);
        } else if (choice == 7) {
            n = read_int_range("Enter n (0..170): ", 0, 170);
            if (n == 0) res = 1.0;
            else if (n == 1) res = 0.0;
            else {
                d0 = 1.0;
                d1 = 0.0;
                for (i = 2; i <= n; i++) {
                    d2 = (double)(i - 1) * (d1 + d0);
                    d0 = d1;
                    d1 = d2;
                }
                res = d1;
            }
        } else {
            n = read_int_range("Enter n (0..500): ", 0, 500);
            res = comb_nCr(2 * n, n) / (double)(n + 1);
        }

        g_ans = res;
        cout << "Result = "; print_num(res); cout << "\n";
    }
}

long nt_gcd(long a, long b) {
    long t;
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        t = a % b;
        a = b;
        b = t;
    }
    return a;
}

int nt_is_prime(long n) {
    long i;
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if (n % 2 == 0 || n % 3 == 0) return 0;
    for (i = 5; i * i <= n; i += 6) {
        if (n % i == 0 || n % (i + 2) == 0) return 0;
    }
    return 1;
}

long nt_mod_pow(long base, long exp_v, long mod_v) {
    long res;
    long b;
    if (mod_v == 1) return 0;
    res = 1;
    b = base % mod_v;
    if (b < 0) b += mod_v;
    while (exp_v > 0) {
        if (exp_v % 2 == 1) {

            res = (long)fmod((double)res * (double)b, (double)mod_v);
        }
        exp_v /= 2;
        b = (long)fmod((double)b * (double)b, (double)mod_v);
    }
    return res;
}

void feat_number_theory(void) {
    int choice;
    long a;
    long b;
    long m;
    long n;
    long temp;
    long rev;
    long sum;
    long digits;
    long p;
    long cnt;
    long i;
    long j;
    double f0;
    double f1;
    double f2;

    while (1) {
        print_line_sep();
        cout << "6. NUMBER THEORY\n";
        print_line_sep();
        cout << " 1) GCD and LCM              6) Euler totient phi(n)\n";
        cout << " 2) Prime check              7) Digit tools (sum/rev/pal/Arm)\n";
        cout << " 3) Prime factorisation      8) Divisors & perfect/abundant\n";
        cout << " 4) Primes up to N (Sieve)   9) Modular power (a^b mod m)\n";
        cout << " 5) Fibonacci (nth & list)   0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 9);
        if (choice == 0) return;

        if (choice == 1) {
            a = (long)read_int_range("Enter integer a: ", -100000000, 100000000);
            b = (long)read_int_range("Enter integer b: ", -100000000, 100000000);
            m = nt_gcd(a, b);
            cout << "GCD = " << m << "\n";
            if (m == 0) cout << "LCM = 0\n";
            else {
                cout << "LCM = ";
                print_num(fabs((double)a / (double)m * (double)b));
                cout << "\n";
            }
            g_ans = (double)m;
        } else if (choice == 2) {
            n = (long)read_int_range("Enter integer n: ", -100000000, 100000000);
            if (nt_is_prime(n)) cout << n << " is PRIME.\n";
            else cout << n << " is NOT prime.\n";
            g_ans = (double)nt_is_prime(n);
        } else if (choice == 3) {
            n = (long)read_int_range("Enter integer n (>= 2): ", 2, 100000000);
            temp = n;
            cout << n << " = ";
            cnt = 0;
            for (p = 2; p * p <= temp; p++) {
                if (temp % p == 0) {
                    j = 0;
                    while (temp % p == 0) {
                        temp /= p;
                        j++;
                    }
                    if (cnt > 0) cout << " * ";
                    cout << p;
                    if (j > 1) cout << "^" << j;
                    cnt++;
                }
            }
            if (temp > 1) {
                if (cnt > 0) cout << " * ";
                cout << temp;
            }
            cout << "\n";
        } else if (choice == 4) {
            n = (long)read_int_range("Enter N (2..10000): ", 2, MAX_SIEVE);
            for (i = 0; i <= n; i++) g_sieve[i] = 1;
            g_sieve[0] = 0;
            g_sieve[1] = 0;
            for (i = 2; i * i <= n; i++) {
                if (g_sieve[i]) {
                    for (j = i * i; j <= n; j += i) g_sieve[j] = 0;
                }
            }
            cnt = 0;
            cout << "Primes up to " << n << ":\n";
            for (i = 2; i <= n; i++) {
                if (g_sieve[i]) {
                    cout << i << " ";
                    cnt++;
                    if (cnt % 12 == 0) cout << "\n";
                }
            }
            cout << "\nTotal count = " << cnt << "\n";
            g_ans = (double)cnt;
        } else if (choice == 5) {
            n = (long)read_int_range("Enter N (0..100): ", 0, 100);
            f0 = 0.0;
            f1 = 1.0;
            cout << "Fibonacci sequence: ";
            for (i = 0; i <= n; i++) {
                if (i == 0) f2 = 0.0;
                else if (i == 1) f2 = 1.0;
                else { f2 = f0 + f1; f0 = f1; f1 = f2; }
                if (i <= 20 || i == n) {
                    cout << setprecision(0) << f2;
                    if (i < n) cout << " ";
                } else if (i == 21) {
                    cout << "... ";
                }
            }
            cout << "\nF(" << n << ") = ";
            cout.setf(ios::fixed, ios::floatfield);
            cout << setprecision(0) << f2 << "\n";
            g_ans = f2;
        } else if (choice == 6) {
            n = (long)read_int_range("Enter n (>= 1): ", 1, 100000000);
            temp = n;
            m = n;
            for (p = 2; p * p <= temp; p++) {
                if (temp % p == 0) {
                    while (temp % p == 0) temp /= p;
                    m -= m / p;
                }
            }
            if (temp > 1) m -= m / temp;
            cout << "phi(" << n << ") = " << m << "\n";
            g_ans = (double)m;
        } else if (choice == 7) {
            n = (long)read_int_range("Enter non-negative integer n: ", 0, 100000000);
            temp = n;
            sum = 0;
            rev = 0;
            digits = 0;
            if (temp == 0) digits = 1;
            while (temp > 0) {
                sum += temp % 10;
                rev = rev * 10 + (temp % 10);
                temp /= 10;
                digits++;
            }
            temp = n;
            f0 = 0.0;
            if (n == 0) f0 = 0.0;
            while (temp > 0) {
                f0 += pow((double)(temp % 10), (double)digits);
                temp /= 10;
            }
            cout << "Digit count = " << digits << "\n";
            cout << "Digit sum   = " << sum << "\n";
            cout << "Reversed    = " << rev << "\n";
            cout << "Palindrome  = " << (rev == n ? "Yes" : "No") << "\n";
            cout << "Armstrong   = " << (fabs(f0 - (double)n) < 0.5 ? "Yes" : "No") << "\n";
            g_ans = (double)sum;
        } else if (choice == 8) {
            n = (long)read_int_range("Enter positive integer n: ", 1, 100000000);
            sum = 0;
            cout << "Divisors: ";
            for (i = 1; i * i <= n; i++) {
                if (n % i == 0) {
                    cout << i << " ";
                    if (i < n) sum += i;
                    if (i * i != n && (n / i) < n) sum += (n / i);
                }
            }
            for (i = (long)sqrt((double)n); i >= 1; i--) {
                if (n % i == 0 && i * i != n) {
                    cout << (n / i) << " ";
                }
            }
            cout << "\nProper divisor sum = " << sum << "\n";
            if (sum == n) cout << "Classification: PERFECT\n";
            else if (sum > n) cout << "Classification: ABUNDANT\n";
            else cout << "Classification: DEFICIENT\n";
            g_ans = (double)sum;
        } else {
            a = (long)read_int_range("Enter base a: ", -100000000, 100000000);
            b = (long)read_int_range("Enter exponent b (>= 0): ", 0, 100000000);
            m = (long)read_int_range("Enter modulus m (>= 1): ", 1, 100000000);
            n = nt_mod_pow(a, b, m);
            cout << "(" << a << "^" << b << ") mod " << m << " = " << n << "\n";
            g_ans = (double)n;
        }
    }
}

void feat_quadratic(void) {
    double a;
    double b;
    double c;
    double d;
    double r1;
    double r2;
    double re;
    double im;
    double vx;
    double vy;

    print_line_sep();
    cout << "7. QUADRATIC SOLVER (ax^2 + bx + c = 0)\n";
    print_line_sep();
    a = read_double_expr("Enter a: ");
    b = read_double_expr("Enter b: ");
    c = read_double_expr("Enter c: ");

    if (fabs(a) < EPS) {
        if (fabs(b) < EPS) {
            cout << (fabs(c) < EPS ? "Infinite solutions (0 = 0).\n" : "No solution.\n");
        } else {
            r1 = -c / b;
            cout << "Linear equation. Root x = "; print_num(r1); cout << "\n";
            g_ans = r1;
        }
        return;
    }

    d = b * b - 4.0 * a * c;
    vx = -b / (2.0 * a);
    vy = a * vx * vx + b * vx + c;

    cout << "Discriminant D = "; print_num(d); cout << "\n";
    cout << "Vertex = ("; print_num(vx); cout << ", "; print_num(vy); cout << ")\n";

    if (d > EPS) {
        r1 = (-b + sqrt(d)) / (2.0 * a);
        r2 = (-b - sqrt(d)) / (2.0 * a);
        cout << "Two distinct real roots:\n";
        cout << "  x1 = "; print_num(r1); cout << "\n";
        cout << "  x2 = "; print_num(r2); cout << "\n";
        g_ans = r1;
    } else if (fabs(d) <= EPS) {
        r1 = -b / (2.0 * a);
        cout << "One repeated real root:\n";
        cout << "  x1 = x2 = "; print_num(r1); cout << "\n";
        g_ans = r1;
    } else {
        re = -b / (2.0 * a);
        im = fabs(sqrt(-d) / (2.0 * a));
        cout << "Two complex conjugate roots:\n";
        cout << "  x1 = "; print_num(re); cout << " + "; print_num(im); cout << "i\n";
        cout << "  x2 = "; print_num(re); cout << " - "; print_num(im); cout << "i\n";
        g_ans = re;
    }
}

void feat_linear_system(void) {
    int n;
    int i;
    int j;
    int k;
    int row;
    int col;
    int piv;
    int rank;
    int inconsistent;
    double max_v;
    double tmp;
    double factor;

    print_line_sep();
    cout << "8. LINEAR SYSTEM SOLVER (Gauss-Jordan, up to 10 variables)\n";
    print_line_sep();
    n = read_int_range("Number of variables (1..10): ", 1, MAX_MAT);

    cout << "Enter augmented matrix [A | b] (" << n << " equations):\n";
    for (i = 0; i < n; i++) {
        cout << "--- Equation " << (i + 1) << " ---\n";
        for (j = 0; j < n; j++) {
            cout << "  a[" << (i + 1) << "][" << (j + 1) << "]: ";
            g_aug[i][j] = read_double_expr("");
        }
        cout << "  b[" << (i + 1) << "]: ";
        g_aug[i][n] = read_double_expr("");
    }

    row = 0;
    for (col = 0; col < n && row < n; col++) {
        piv = row;
        max_v = fabs(g_aug[row][col]);
        for (i = row + 1; i < n; i++) {
            if (fabs(g_aug[i][col]) > max_v) {
                max_v = fabs(g_aug[i][col]);
                piv = i;
            }
        }
        if (max_v < 1e-10) continue;

        if (piv != row) {
            for (j = col; j <= n; j++) {
                tmp = g_aug[row][j];
                g_aug[row][j] = g_aug[piv][j];
                g_aug[piv][j] = tmp;
            }
        }

        factor = g_aug[row][col];
        for (j = col; j <= n; j++) {
            g_aug[row][j] /= factor;
        }

        for (i = 0; i < n; i++) {
            if (i != row && fabs(g_aug[i][col]) > 1e-12) {
                factor = g_aug[i][col];
                for (j = col; j <= n; j++) {
                    g_aug[i][j] -= factor * g_aug[row][j];
                }
            }
        }
        row++;
    }

    rank = row;
    inconsistent = 0;
    for (i = rank; i < n; i++) {
        k = 1;
        for (j = 0; j < n; j++) {
            if (fabs(g_aug[i][j]) > 1e-9) k = 0;
        }
        if (k && fabs(g_aug[i][n]) > 1e-9) {
            inconsistent = 1;
            break;
        }
    }

    if (inconsistent) {
        cout << "System is INCONSISTENT (no solution).\n";
    } else if (rank < n) {
        cout << "System has INFINITELY MANY solutions (rank " << rank << " < " << n << ").\n";
    } else {
        cout << "Unique solution:\n";
        for (i = 0; i < n; i++) {
            cout << "  x" << (i + 1) << " = ";
            print_num(g_aug[i][n]);
            cout << "\n";
        }
        g_ans = g_aug[0][n];
    }
}

void read_matrix(double m[MAX_MAT][MAX_MAT], int r, int c, const char *name) {
    int i;
    int j;
    cout << "Enter Matrix " << name << " (" << r << "x" << c << "):\n";
    for (i = 0; i < r; i++) {
        for (j = 0; j < c; j++) {
            cout << "  " << name << "[" << (i + 1) << "][" << (j + 1) << "]: ";
            m[i][j] = read_double_expr("");
        }
    }
}

void print_matrix(double m[MAX_MAT][MAX_MAT], int r, int c) {
    int i;
    int j;
    for (i = 0; i < r; i++) {
        cout << "  [ ";
        for (j = 0; j < c; j++) {
            print_num(m[i][j]);
            cout << " ";
        }
        cout << "]\n";
    }
}

double matrix_det(double src[MAX_MAT][MAX_MAT], int n) {
    int i;
    int j;
    int k;
    int piv;
    int sign;
    double max_v;
    double tmp;
    double factor;
    double det;

    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) g_aug[i][j] = src[i][j];
    }

    sign = 1;
    det = 1.0;
    for (k = 0; k < n; k++) {
        piv = k;
        max_v = fabs(g_aug[k][k]);
        for (i = k + 1; i < n; i++) {
            if (fabs(g_aug[i][k]) > max_v) {
                max_v = fabs(g_aug[i][k]);
                piv = i;
            }
        }
        if (max_v < 1e-12) return 0.0;
        if (piv != k) {
            for (j = k; j < n; j++) {
                tmp = g_aug[k][j];
                g_aug[k][j] = g_aug[piv][j];
                g_aug[piv][j] = tmp;
            }
            sign = -sign;
        }
        det *= g_aug[k][k];
        for (i = k + 1; i < n; i++) {
            factor = g_aug[i][k] / g_aug[k][k];
            for (j = k; j < n; j++) {
                g_aug[i][j] -= factor * g_aug[k][j];
            }
        }
    }
    return det * (double)sign;
}

int matrix_inverse(double src[MAX_MAT][MAX_MAT], double dst[MAX_MAT][MAX_MAT], int n) {
    int i;
    int j;
    int k;
    int piv;
    double max_v;
    double tmp;
    double factor;

    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) {
            g_aug[i][j] = src[i][j];
            g_aug[i][n + j] = (i == j) ? 1.0 : 0.0;
        }
    }

    for (k = 0; k < n; k++) {
        piv = k;
        max_v = fabs(g_aug[k][k]);
        for (i = k + 1; i < n; i++) {
            if (fabs(g_aug[i][k]) > max_v) {
                max_v = fabs(g_aug[i][k]);
                piv = i;
            }
        }
        if (max_v < 1e-12) return 0;
        if (piv != k) {
            for (j = 0; j < 2 * n; j++) {
                tmp = g_aug[k][j];
                g_aug[k][j] = g_aug[piv][j];
                g_aug[piv][j] = tmp;
            }
        }
        factor = g_aug[k][k];
        for (j = 0; j < 2 * n; j++) g_aug[k][j] /= factor;
        for (i = 0; i < n; i++) {
            if (i != k) {
                factor = g_aug[i][k];
                for (j = 0; j < 2 * n; j++) {
                    g_aug[i][j] -= factor * g_aug[k][j];
                }
            }
        }
    }

    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) dst[i][j] = g_aug[i][n + j];
    }
    return 1;
}

void feat_matrices(void) {
    int choice;
    int r1;
    int c1;
    int r2;
    int c2;
    int i;
    int j;
    int k;
    int p;
    double s;
    double det;

    while (1) {
        print_line_sep();
        cout << "9. MATRICES (up to 10x10)\n";
        print_line_sep();
        cout << " 1) Add (A + B)              6) Determinant det(A)\n";
        cout << " 2) Subtract (A - B)         7) Inverse (A^-1)\n";
        cout << " 3) Multiply (A * B)         8) Trace tr(A)\n";
        cout << " 4) Scalar multiply (k * A)  9) Power (A^p)\n";
        cout << " 5) Transpose (A^T)          0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 9);
        if (choice == 0) return;

        if (choice == 1 || choice == 2) {
            r1 = read_int_range("Rows (1..10): ", 1, MAX_MAT);
            c1 = read_int_range("Cols (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, c1, "A");
            read_matrix(g_matB, r1, c1, "B");
            for (i = 0; i < r1; i++) {
                for (j = 0; j < c1; j++) {
                    g_matC[i][j] = (choice == 1) ? (g_matA[i][j] + g_matB[i][j])
                                                 : (g_matA[i][j] - g_matB[i][j]);
                }
            }
            cout << "Result:\n";
            print_matrix(g_matC, r1, c1);
        } else if (choice == 3) {
            r1 = read_int_range("Rows of A (1..10): ", 1, MAX_MAT);
            c1 = read_int_range("Cols of A (1..10): ", 1, MAX_MAT);
            r2 = read_int_range("Rows of B (1..10): ", 1, MAX_MAT);
            c2 = read_int_range("Cols of B (1..10): ", 1, MAX_MAT);
            if (c1 != r2) {
                cout << "Error: Cols of A must equal Rows of B.\n";
                continue;
            }
            read_matrix(g_matA, r1, c1, "A");
            read_matrix(g_matB, r2, c2, "B");
            for (i = 0; i < r1; i++) {
                for (j = 0; j < c2; j++) {
                    s = 0.0;
                    for (k = 0; k < c1; k++) s += g_matA[i][k] * g_matB[k][j];
                    g_matC[i][j] = s;
                }
            }
            cout << "A * B:\n";
            print_matrix(g_matC, r1, c2);
        } else if (choice == 4) {
            r1 = read_int_range("Rows (1..10): ", 1, MAX_MAT);
            c1 = read_int_range("Cols (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, c1, "A");
            s = read_double_expr("Scalar k: ");
            for (i = 0; i < r1; i++) {
                for (j = 0; j < c1; j++) g_matC[i][j] = s * g_matA[i][j];
            }
            cout << "k * A:\n";
            print_matrix(g_matC, r1, c1);
        } else if (choice == 5) {
            r1 = read_int_range("Rows (1..10): ", 1, MAX_MAT);
            c1 = read_int_range("Cols (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, c1, "A");
            for (i = 0; i < r1; i++) {
                for (j = 0; j < c1; j++) g_matC[j][i] = g_matA[i][j];
            }
            cout << "A^T:\n";
            print_matrix(g_matC, c1, r1);
        } else if (choice == 6) {
            r1 = read_int_range("Order n of square matrix (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, r1, "A");
            det = matrix_det(g_matA, r1);
            g_ans = det;
            cout << "det(A) = "; print_num(det); cout << "\n";
        } else if (choice == 7) {
            r1 = read_int_range("Order n of square matrix (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, r1, "A");
            if (!matrix_inverse(g_matA, g_matC, r1)) {
                cout << "Error: Matrix is singular (det = 0), no inverse exists.\n";
            } else {
                cout << "A^-1:\n";
                print_matrix(g_matC, r1, r1);
            }
        } else if (choice == 8) {
            r1 = read_int_range("Order n of square matrix (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, r1, "A");
            s = 0.0;
            for (i = 0; i < r1; i++) s += g_matA[i][i];
            g_ans = s;
            cout << "tr(A) = "; print_num(s); cout << "\n";
        } else {
            r1 = read_int_range("Order n of square matrix (1..10): ", 1, MAX_MAT);
            read_matrix(g_matA, r1, r1, "A");
            p = read_int_range("Exponent p (0..20): ", 0, 20);
            for (i = 0; i < r1; i++) {
                for (j = 0; j < r1; j++) g_matC[i][j] = (i == j) ? 1.0 : 0.0;
            }
            for (k = 0; k < p; k++) {
                for (i = 0; i < r1; i++) {
                    for (j = 0; j < r1; j++) g_matB[i][j] = g_matC[i][j];
                }
                for (i = 0; i < r1; i++) {
                    for (j = 0; j < r1; j++) {
                        s = 0.0;
                        for (c1 = 0; c1 < r1; c1++) s += g_matB[i][c1] * g_matA[c1][j];
                        g_matC[i][j] = s;
                    }
                }
            }
            cout << "A^" << p << ":\n";
            print_matrix(g_matC, r1, r1);
        }
    }
}

void print_complex(double re, double im) {
    print_num(re);
    if (im >= -1e-13) {
        cout << " + ";
        print_num(fabs(im));
        cout << "i";
    } else {
        cout << " - ";
        print_num(fabs(im));
        cout << "i";
    }
}

void feat_complex(void) {
    int choice;
    double r1;
    double i1;
    double r2;
    double i2;
    double rr;
    double ri;
    double denom;
    double mod_v;
    double arg_v;
    double n_pow;

    while (1) {
        print_line_sep();
        cout << "10. COMPLEX NUMBERS\n";
        print_line_sep();
        cout << " 1) Add (z1 + z2)            6) Argument arg(z)\n";
        cout << " 2) Subtract (z1 - z2)       7) Conjugate (z*)\n";
        cout << " 3) Multiply (z1 * z2)       8) Power (De Moivre z^n)\n";
        cout << " 4) Divide (z1 / z2)         9) Square root sqrt(z)\n";
        cout << " 5) Modulus |z|             10) Polar -> Rectangular\n";
        cout << " 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 10);
        if (choice == 0) return;

        if (choice >= 1 && choice <= 4) {
            r1 = read_double_expr("z1 real part: ");
            i1 = read_double_expr("z1 imag part: ");
            r2 = read_double_expr("z2 real part: ");
            i2 = read_double_expr("z2 imag part: ");
            if (choice == 1) { rr = r1 + r2; ri = i1 + i2; }
            else if (choice == 2) { rr = r1 - r2; ri = i1 - i2; }
            else if (choice == 3) { rr = r1 * r2 - i1 * i2; ri = r1 * i2 + i1 * r2; }
            else {
                denom = r2 * r2 + i2 * i2;
                if (denom < EPS) { cout << "Error: Division by 0+0i.\n"; continue; }
                rr = (r1 * r2 + i1 * i2) / denom;
                ri = (i1 * r2 - r1 * i2) / denom;
            }
            cout << "Result = "; print_complex(rr, ri); cout << "\n";
            g_ans = rr;
        } else if (choice == 10) {
            mod_v = read_double_expr("Enter modulus r (>= 0): ");
            arg_v = read_double_expr(g_deg_mode ? "Enter angle theta (deg): "
                                                : "Enter angle theta (rad): ");
            rr = mod_v * cos(to_rad(arg_v));
            ri = mod_v * sin(to_rad(arg_v));
            cout << "Rectangular = "; print_complex(rr, ri); cout << "\n";
            g_ans = rr;
        } else {
            r1 = read_double_expr("z real part: ");
            i1 = read_double_expr("z imag part: ");
            mod_v = sqrt(r1 * r1 + i1 * i1);
            arg_v = atan2(i1, r1);
            if (choice == 5) {
                cout << "|z| = "; print_num(mod_v); cout << "\n";
                g_ans = mod_v;
            } else if (choice == 6) {
                cout << "arg(z) = "; print_num(from_rad(arg_v));
                cout << (g_deg_mode ? " deg\n" : " rad\n");
                g_ans = from_rad(arg_v);
            } else if (choice == 7) {
                cout << "z* = "; print_complex(r1, -i1); cout << "\n";
                g_ans = r1;
            } else if (choice == 8) {
                n_pow = read_double_expr("Enter power n: ");
                if (mod_v < EPS && n_pow < 0.0) {
                    cout << "Error: 0 raised to negative power.\n";
                    continue;
                }
                rr = pow(mod_v, n_pow) * cos(n_pow * arg_v);
                ri = pow(mod_v, n_pow) * sin(n_pow * arg_v);
                cout << "z^n = "; print_complex(rr, ri); cout << "\n";
                g_ans = rr;
            } else {
                rr = sqrt(mod_v) * cos(arg_v / 2.0);
                ri = sqrt(mod_v) * sin(arg_v / 2.0);
                cout << "Principal sqrt(z) = "; print_complex(rr, ri); cout << "\n";
                cout << "Other root        = "; print_complex(-rr, -ri); cout << "\n";
                g_ans = rr;
            }
        }
    }
}

void sort_double_arr(double *arr, int n) {
    int i;
    int j;
    double tmp;
    for (i = 0; i < n - 1; i++) {
        for (j = 0; j < n - 1 - i; j++) {
            if (arr[j] > arr[j + 1]) {
                tmp = arr[j];
                arr[j] = arr[j + 1];
                arr[j + 1] = tmp;
            }
        }
    }
}

void feat_statistics(void) {
    int choice;
    int n;
    int i;
    int cur_cnt;
    int best_cnt;
    int pos_all;
    double sum;
    double mean;
    double median;
    double mode_val;
    double min_v;
    double max_v;
    double var_p;
    double var_s;
    double log_sum;
    double inv_sum;
    double sx;
    double sy;
    double sxx;
    double syy;
    double sxy;
    double mx;
    double my;
    double slope;
    double intercept;
    double r_corr;
    double x_pred;

    while (1) {
        print_line_sep();
        cout << "11. STATISTICS AND LINEAR REGRESSION\n";
        print_line_sep();
        cout << " 1) Descriptive statistics (1-variable)\n";
        cout << " 2) Linear regression & correlation (x, y) + prediction\n";
        cout << " 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 2);
        if (choice == 0) return;

        if (choice == 1) {
            n = read_int_range("Number of data points (1..500): ", 1, MAX_STAT);
            sum = 0.0;
            log_sum = 0.0;
            inv_sum = 0.0;
            pos_all = 1;
            for (i = 0; i < n; i++) {
                cout << "  x[" << (i + 1) << "]: ";
                g_stat_x[i] = read_double_expr("");
                g_stat_y[i] = g_stat_x[i];
                sum += g_stat_x[i];
                if (g_stat_x[i] <= 0.0) pos_all = 0;
                else {
                    log_sum += log(g_stat_x[i]);
                    inv_sum += 1.0 / g_stat_x[i];
                }
            }
            sort_double_arr(g_stat_y, n);
            mean = sum / (double)n;
            min_v = g_stat_y[0];
            max_v = g_stat_y[n - 1];
            median = (n % 2 == 1) ? g_stat_y[n / 2]
                                  : 0.5 * (g_stat_y[n / 2 - 1] + g_stat_y[n / 2]);

            best_cnt = 1;
            cur_cnt = 1;
            mode_val = g_stat_y[0];
            for (i = 1; i < n; i++) {
                if (fabs(g_stat_y[i] - g_stat_y[i - 1]) < 1e-9) cur_cnt++;
                else cur_cnt = 1;
                if (cur_cnt > best_cnt) {
                    best_cnt = cur_cnt;
                    mode_val = g_stat_y[i];
                }
            }

            var_p = 0.0;
            for (i = 0; i < n; i++) {
                var_p += (g_stat_x[i] - mean) * (g_stat_x[i] - mean);
            }
            var_s = (n > 1) ? (var_p / (double)(n - 1)) : 0.0;
            var_p /= (double)n;

            print_line_sep();
            cout << "Mean          = "; print_num(mean); cout << "\n";
            cout << "Median        = "; print_num(median); cout << "\n";
            if (best_cnt > 1) {
                cout << "Mode          = "; print_num(mode_val);
                cout << " (freq " << best_cnt << ")\n";
            } else {
                cout << "Mode          = None (all unique)\n";
            }
            cout << "Min / Max     = "; print_num(min_v); cout << " / "; print_num(max_v); cout << "\n";
            cout << "Range         = "; print_num(max_v - min_v); cout << "\n";
            cout << "Pop Variance  = "; print_num(var_p); cout << "\n";
            cout << "Pop Std Dev   = "; print_num(sqrt(var_p)); cout << "\n";
            if (n > 1) {
                cout << "Sample Var    = "; print_num(var_s); cout << "\n";
                cout << "Sample StdDev = "; print_num(sqrt(var_s)); cout << "\n";
            }
            if (pos_all) {
                cout << "Geometric Mean= "; print_num(exp(log_sum / (double)n)); cout << "\n";
                cout << "Harmonic Mean = "; print_num((double)n / inv_sum); cout << "\n";
            } else {
                cout << "Geometric/Harmonic Mean: require all values > 0.\n";
            }
            g_ans = mean;
        } else {
            n = read_int_range("Number of (x, y) pairs (2..500): ", 2, MAX_STAT);
            sx = sy = sxx = syy = sxy = 0.0;
            for (i = 0; i < n; i++) {
                cout << "  x[" << (i + 1) << "]: ";
                g_stat_x[i] = read_double_expr("");
                cout << "  y[" << (i + 1) << "]: ";
                g_stat_y[i] = read_double_expr("");
                sx += g_stat_x[i];
                sy += g_stat_y[i];
            }
            mx = sx / (double)n;
            my = sy / (double)n;
            for (i = 0; i < n; i++) {
                sxx += (g_stat_x[i] - mx) * (g_stat_x[i] - mx);
                syy += (g_stat_y[i] - my) * (g_stat_y[i] - my);
                sxy += (g_stat_x[i] - mx) * (g_stat_y[i] - my);
            }
            if (sxx < EPS) {
                cout << "Error: All x values are identical; regression undefined.\n";
                continue;
            }
            slope = sxy / sxx;
            intercept = my - slope * mx;
            r_corr = (syy < EPS) ? 0.0 : (sxy / sqrt(sxx * syy));

            print_line_sep();
            cout << "Regression line: y = "; print_num(slope);
            cout << "*x + "; print_num(intercept); cout << "\n";
            cout << "Correlation r  = "; print_num(r_corr); cout << "\n";
            cout << "R^2            = "; print_num(r_corr * r_corr); cout << "\n";
            x_pred = read_double_expr("Enter x to predict y (or 0): ");
            cout << "Predicted y    = "; print_num(slope * x_pred + intercept); cout << "\n";
            g_ans = slope * x_pred + intercept;
        }
    }
}

int eval_fx(double x, double *y) {
    return eval_expression(g_fx_buf, y, 1, x);
}

void feat_calculus(void) {
    int choice;
    int n;
    int i;
    int iter;
    double x;
    double a;
    double b;
    double h;
    double y;
    double ym;
    double yp;
    double sum;
    double fa;
    double fb;
    double fm;
    double df;
    double mid;
    double step;

    print_line_sep();
    cout << "12. CALCULUS & NUMERICAL METHODS\n";
    print_line_sep();
    cout << "Enter f(x) using variable 'x' (e.g. x^3 - 2*x - 5, sin(x)):\n";
    read_line("f(x) = ", g_fx_buf, BUF_LEN);
    if (!eval_fx(1.0, &y)) {
        cout << "Warning/Error at x=1: " << g_expr_errmsg << "\n";
    }

    while (1) {
        print_line_sep();
        cout << "f(x) = " << g_fx_buf << "\n";
        cout << " 1) Evaluate f(x)            5) Newton-Raphson root\n";
        cout << " 2) Derivative f'(x)         6) Bisection root\n";
        cout << " 3) 2nd Derivative f''(x)    7) Table of values\n";
        cout << " 4) Integral (Simpson)       8) Change f(x)\n";
        cout << " 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 8);
        if (choice == 0) return;

        if (choice == 8) {
            read_line("New f(x) = ", g_fx_buf, BUF_LEN);
            continue;
        }

        if (choice == 1) {
            x = read_double_expr("Enter x: ");
            if (eval_fx(x, &y)) {
                g_ans = y;
                cout << "f(x) = "; print_num(y); cout << "\n";
            } else cout << "Error: " << g_expr_errmsg << "\n";
        } else if (choice == 2) {
            x = read_double_expr("Enter x: ");
            h = 1e-5;
            if (eval_fx(x + h, &yp) && eval_fx(x - h, &ym)) {
                y = (yp - ym) / (2.0 * h);
                g_ans = y;
                cout << "f'(x) = "; print_num(y); cout << "\n";
            } else cout << "Error: " << g_expr_errmsg << "\n";
        } else if (choice == 3) {
            x = read_double_expr("Enter x: ");
            h = 1e-4;
            if (eval_fx(x + h, &yp) && eval_fx(x, &y) && eval_fx(x - h, &ym)) {
                sum = (yp - 2.0 * y + ym) / (h * h);
                g_ans = sum;
                cout << "f''(x) = "; print_num(sum); cout << "\n";
            } else cout << "Error: " << g_expr_errmsg << "\n";
        } else if (choice == 4) {
            a = read_double_expr("Lower limit a: ");
            b = read_double_expr("Upper limit b: ");
            n = read_int_range("Even subintervals n (2..2000): ", 2, 2000);
            if (n % 2 != 0) n++;
            h = (b - a) / (double)n;
            if (!eval_fx(a, &fa) || !eval_fx(b, &fb)) {
                cout << "Error at endpoints: " << g_expr_errmsg << "\n";
                continue;
            }
            sum = fa + fb;
            for (i = 1; i < n; i++) {
                if (!eval_fx(a + (double)i * h, &y)) {
                    cout << "Error during integration: " << g_expr_errmsg << "\n";
                    sum = 0.0;
                    break;
                }
                sum += (i % 2 == 0 ? 2.0 : 4.0) * y;
            }
            if (!g_expr_err) {
                sum *= h / 3.0;
                g_ans = sum;
                cout << "Integral (Simpson, n=" << n << ") = "; print_num(sum); cout << "\n";
            }
        } else if (choice == 5) {
            x = read_double_expr("Initial guess x0: ");
            h = 1e-6;
            for (iter = 0; iter < 100; iter++) {
                if (!eval_fx(x, &y) || !eval_fx(x + h, &yp) || !eval_fx(x - h, &ym)) {
                    cout << "Error evaluating f(x).\n";
                    break;
                }
                df = (yp - ym) / (2.0 * h);
                if (fabs(df) < 1e-12) {
                    cout << "Error: Zero derivative encountered.\n";
                    break;
                }
                step = y / df;
                x -= step;
                if (fabs(step) < 1e-10) {
                    g_ans = x;
                    cout << "Root found in " << (iter + 1) << " iterations: x = ";
                    print_num(x); cout << "\n";
                    break;
                }
            }
            if (iter == 100) cout << "Did not converge in 100 iterations. Last x = " << x << "\n";
        } else if (choice == 6) {
            a = read_double_expr("Left bracket a: ");
            b = read_double_expr("Right bracket b: ");
            if (!eval_fx(a, &fa) || !eval_fx(b, &fb)) {
                cout << "Error evaluating endpoints.\n";
                continue;
            }
            if (fa * fb > 0.0) {
                cout << "Error: f(a) and f(b) must have opposite signs.\n";
                continue;
            }
            for (iter = 0; iter < 100; iter++) {
                mid = 0.5 * (a + b);
                if (!eval_fx(mid, &fm)) { cout << "Error.\n"; break; }
                if (fabs(fm) < 1e-10 || fabs(b - a) < 1e-10) break;
                if (fa * fm <= 0.0) { b = mid; fb = fm; }
                else { a = mid; fa = fm; }
            }
            mid = 0.5 * (a + b);
            g_ans = mid;
            cout << "Bisection root: x = "; print_num(mid); cout << "\n";
        } else {
            a = read_double_expr("Start x: ");
            b = read_double_expr("End x: ");
            step = read_double_expr("Step (> 0): ");
            if (step <= 0.0 || b < a) { cout << "Error: Need step > 0 and end >= start.\n"; continue; }
            cout << "   x          |   f(x)\n";
            print_line_sep();
            i = 0;
            for (x = a; x <= b + 1e-9 && i < 100; x += step) {
                print_num(x); cout << "  |  ";
                if (eval_fx(x, &y)) print_num(y);
                else cout << "undef";
                cout << "\n";
                i++;
            }
        }
    }
}

int parse_base_str(const char *s, int base, long *out) {
    int i;
    int neg;
    int d;
    long val;
    char ch;

    i = 0;
    neg = 0;
    if (s[0] == '-') { neg = 1; i = 1; }
    else if (s[0] == '+') { i = 1; }
    if (s[i] == '\0') return 0;

    val = 0;
    while (s[i] != '\0') {
        ch = (char)toupper((unsigned char)s[i]);
        if (ch >= '0' && ch <= '9') d = ch - '0';
        else if (ch >= 'A' && ch <= 'F') d = 10 + (ch - 'A');
        else return 0;
        if (d >= base) return 0;
        val = val * (long)base + (long)d;
        i++;
    }
    *out = neg ? -val : val;
    return 1;
}

void print_in_base(long num, int base) {
    char digits[64];
    int idx;
    unsigned long u;
    int rem;
    const char *hex = "0123456789ABCDEF";

    if (num == 0) { cout << "0"; return; }
    if (num < 0) { cout << "-"; u = (unsigned long)(-num); }
    else u = (unsigned long)num;

    idx = 0;
    while (u > 0 && idx < 63) {
        rem = (int)(u % (unsigned long)base);
        digits[idx++] = hex[rem];
        u /= (unsigned long)base;
    }
    while (idx > 0) {
        cout << digits[--idx];
    }
}

void feat_bases_bitwise(void) {
    int choice;
    int b1;
    int b2;
    int k;
    int pop;
    long a;
    long b;
    long res;
    unsigned long ua;

    while (1) {
        print_line_sep();
        cout << "13. NUMBER BASES (2-16) AND BITWISE\n";
        print_line_sep();
        cout << " 1) Base conversion (2..16)  5) Bitwise NOT (~a)\n";
        cout << " 2) Bitwise AND (a & b)      6) Left shift (a << k)\n";
        cout << " 3) Bitwise OR  (a | b)      7) Right shift (a >> k)\n";
        cout << " 4) Bitwise XOR (a ^ b)      8) Bit count (set bits)\n";
        cout << " 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 8);
        if (choice == 0) return;

        if (choice == 1) {
            b1 = read_int_range("Source base (2..16): ", 2, 16);
            b2 = read_int_range("Target base (2..16): ", 2, 16);
            read_line("Enter number: ", g_line_buf, BUF_LEN);
            if (!parse_base_str(g_line_buf, b1, &a)) {
                cout << "Error: Invalid number for base " << b1 << ".\n";
                continue;
            }
            cout << "Base " << b2 << ": ";
            print_in_base(a, b2);
            cout << " (Decimal: " << a << ")\n";
            g_ans = (double)a;
        } else if (choice >= 2 && choice <= 4) {
            a = (long)read_int_range("Enter integer a: ", -100000000, 100000000);
            b = (long)read_int_range("Enter integer b: ", -100000000, 100000000);
            if (choice == 2) res = a & b;
            else if (choice == 3) res = a | b;
            else res = a ^ b;
            cout << "Decimal = " << res << ", Binary = ";
            print_in_base(res, 2); cout << "\n";
            g_ans = (double)res;
        } else if (choice == 5) {
            a = (long)read_int_range("Enter integer a: ", -100000000, 100000000);
            res = ~a;
            cout << "~a = " << res << "\n";
            g_ans = (double)res;
        } else if (choice == 6 || choice == 7) {
            a = (long)read_int_range("Enter integer a: ", -100000000, 100000000);
            k = read_int_range("Shift count k (0..30): ", 0, 30);
            res = (choice == 6) ? (a << k) : (a >> k);
            cout << "Result = " << res << ", Binary = ";
            print_in_base(res, 2); cout << "\n";
            g_ans = (double)res;
        } else {
            a = (long)read_int_range("Enter non-negative integer: ", 0, 100000000);
            ua = (unsigned long)a;
            pop = 0;
            k = 0;
            if (ua == 0) k = 1;
            while (ua > 0) {
                if (ua & 1UL) pop++;
                ua >>= 1;
                k++;
            }
            cout << "Binary    = "; print_in_base(a, 2); cout << "\n";
            cout << "Set bits  = " << pop << "\n";
            cout << "Bit width = " << k << "\n";
            g_ans = (double)pop;
        }
    }
}

void convert_linear(const char *title, const char **names, const double *to_base, int count) {
    int i;
    int from_u;
    int to_u;
    double val;
    double res;

    print_line_sep();
    cout << title << "\n";
    for (i = 0; i < count; i++) {
        cout << " " << (i + 1) << ") " << names[i] << "\n";
    }
    from_u = read_int_range("From unit: ", 1, count) - 1;
    to_u = read_int_range("To unit: ", 1, count) - 1;
    val = read_double_expr("Enter value: ");
    res = val * to_base[from_u] / to_base[to_u];
    g_ans = res;
    cout << "Result = "; print_num(res); cout << " " << names[to_u] << "\n";
}

void feat_unit_conversion(void) {
    int choice;
    int u1;
    int u2;
    double val;
    double c_val;
    double res;

    const char *len_n[6]  = {"Meter (m)", "Kilometer (km)", "Centimeter (cm)", "Mile (mi)", "Foot (ft)", "Inch (in)"};
    double      len_f[6]  = {1.0, 1000.0, 0.01, 1609.344, 0.3048, 0.0254};

    const char *mass_n[5] = {"Kilogram (kg)", "Gram (g)", "Milligram (mg)", "Pound (lb)", "Ounce (oz)"};
    double      mass_f[5] = {1.0, 0.001, 1e-6, 0.45359237, 0.028349523125};

    const char *time_n[5] = {"Second (s)", "Minute (min)", "Hour (h)", "Day (d)", "Week (wk)"};
    double      time_f[5] = {1.0, 60.0, 3600.0, 86400.0, 604800.0};

    const char *spd_n[4]  = {"m/s", "km/h", "mph", "knots"};
    double      spd_f[4]  = {1.0, 1.0 / 3.6, 0.44704, 0.514444};

    const char *area_n[5] = {"sq meter (m^2)", "sq km (km^2)", "hectare (ha)", "acre", "sq foot (ft^2)"};
    double      area_f[5] = {1.0, 1e6, 10000.0, 4046.8564224, 0.09290304};

    const char *vol_n[5]  = {"Liter (L)", "Milliliter (mL)", "Cubic meter (m^3)", "US Gallon (gal)", "Cubic foot (ft^3)"};
    double      vol_f[5]  = {1.0, 0.001, 1000.0, 3.785411784, 28.316846592};

    while (1) {
        print_line_sep();
        cout << "14. UNIT CONVERSION\n";
        print_line_sep();
        cout << " 1) Length     4) Time       7) Volume\n";
        cout << " 2) Mass       5) Speed      0) Back to Main Menu\n";
        cout << " 3) Temp       6) Area\n";
        choice = read_int_range("Choice: ", 0, 7);
        if (choice == 0) return;

        if (choice == 1) convert_linear("LENGTH", len_n, len_f, 6);
        else if (choice == 2) convert_linear("MASS", mass_n, mass_f, 5);
        else if (choice == 3) {
            cout << "TEMPERATURE: 1) Celsius (C)  2) Fahrenheit (F)  3) Kelvin (K)\n";
            u1 = read_int_range("From: ", 1, 3);
            u2 = read_int_range("To: ", 1, 3);
            val = read_double_expr("Value: ");
            if (u1 == 1) c_val = val;
            else if (u1 == 2) c_val = (val - 32.0) * 5.0 / 9.0;
            else c_val = val - 273.15;

            if (u2 == 1) res = c_val;
            else if (u2 == 2) res = c_val * 9.0 / 5.0 + 32.0;
            else res = c_val + 273.15;
            g_ans = res;
            cout << "Result = "; print_num(res); cout << "\n";
        } else if (choice == 4) convert_linear("TIME", time_n, time_f, 5);
        else if (choice == 5) convert_linear("SPEED", spd_n, spd_f, 4);
        else if (choice == 6) convert_linear("AREA", area_n, area_f, 5);
        else convert_linear("VOLUME", vol_n, vol_f, 5);
    }
}

void feat_finance(void) {
    int choice;
    double p;
    double r;
    double t;
    double n;
    double a;
    double b;
    double res;
    double emi;

    while (1) {
        print_line_sep();
        cout << "15. PERCENTAGE AND FINANCE\n";
        print_line_sep();
        cout << " 1) Percentage change        5) Discount & Tax\n";
        cout << " 2) Simple interest          6) Profit / Loss %\n";
        cout << " 3) Compound interest        7) Rule of 72\n";
        cout << " 4) Loan EMI                 0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 7);
        if (choice == 0) return;

        if (choice == 1) {
            a = read_double_expr("Old value: ");
            b = read_double_expr("New value: ");
            if (fabs(a) < EPS) { cout << "Error: Old value cannot be 0.\n"; continue; }
            res = ((b - a) / a) * 100.0;
            g_ans = res;
            cout << "Percentage change = "; print_num(res); cout << "%\n";
        } else if (choice == 2) {
            p = read_double_expr("Principal P: ");
            r = read_double_expr("Annual rate R (%): ");
            t = read_double_expr("Time T (years): ");
            res = p * r * t / 100.0;
            g_ans = res;
            cout << "Simple Interest = "; print_num(res);
            cout << ", Total = "; print_num(p + res); cout << "\n";
        } else if (choice == 3) {
            p = read_double_expr("Principal P: ");
            r = read_double_expr("Annual rate R (%): ");
            t = read_double_expr("Time T (years): ");
            n = read_double_expr("Compounds per year n (e.g. 1, 4, 12): ");
            if (n <= 0.0) { cout << "Error: n must be > 0.\n"; continue; }
            a = p * pow(1.0 + (r / 100.0) / n, n * t);
            g_ans = a;
            cout << "Final Amount = "; print_num(a);
            cout << ", Compound Interest = "; print_num(a - p); cout << "\n";
        } else if (choice == 4) {
            p = read_double_expr("Loan Principal P: ");
            r = read_double_expr("Annual interest rate (%): ");
            t = read_double_expr("Tenure (months): ");
            if (t <= 0.0) { cout << "Error: Tenure must be > 0.\n"; continue; }
            a = (r / 12.0) / 100.0;
            if (fabs(a) < EPS) emi = p / t;
            else emi = p * a * pow(1.0 + a, t) / (pow(1.0 + a, t) - 1.0);
            g_ans = emi;
            cout << "Monthly EMI   = "; print_num(emi); cout << "\n";
            cout << "Total Payment = "; print_num(emi * t); cout << "\n";
            cout << "Total Interest= "; print_num(emi * t - p); cout << "\n";
        } else if (choice == 5) {
            p = read_double_expr("Marked price: ");
            a = read_double_expr("Discount (%): ");
            b = read_double_expr("Tax (%): ");
            res = p * (1.0 - a / 100.0) * (1.0 + b / 100.0);
            g_ans = res;
            cout << "Final Price = "; print_num(res); cout << "\n";
        } else if (choice == 6) {
            a = read_double_expr("Cost Price (CP): ");
            b = read_double_expr("Selling Price (SP): ");
            if (fabs(a) < EPS) { cout << "Error: CP cannot be 0.\n"; continue; }
            res = ((b - a) / a) * 100.0;
            g_ans = res;
            if (res >= 0.0) { cout << "Profit = "; print_num(b - a); cout << " ("; print_num(res); cout << "%)\n"; }
            else { cout << "Loss = "; print_num(a - b); cout << " ("; print_num(-res); cout << "%)\n"; }
        } else {
            r = read_double_expr("Annual return rate (% > 0): ");
            if (r <= 0.0) { cout << "Error: Rate must be > 0.\n"; continue; }
            res = 72.0 / r;
            g_ans = res;
            cout << "Approx years to double = "; print_num(res); cout << " years\n";
        }
    }
}

void feat_geometry(void) {
    int choice;
    int sub;
    double a;
    double b;
    double c;
    double h;
    double r;
    double s;
    double area;
    double perim;
    double vol;
    double x1;
    double y1;
    double x2;
    double y2;
    double x3;
    double y3;

    while (1) {
        print_line_sep();
        cout << "16. GEOMETRY & COORDINATE GEOMETRY\n";
        print_line_sep();
        cout << " 1) Circle       6) Ellipse      11) Cone         16) Coord: Dist/Mid/Slope\n";
        cout << " 2) Rectangle    7) Reg Polygon  12) Cuboid       17) Coord: Triangle Area\n";
        cout << " 3) Triangle     8) Sector       13) Cube          0) Back to Main Menu\n";
        cout << " 4) Trapezium    9) Sphere       14) Pyramid\n";
        cout << " 5) Parallelog. 10) Cylinder\n";
        choice = read_int_range("Choice: ", 0, 17);
        if (choice == 0) return;

        if (choice == 1) {
            r = read_double_expr("Radius r: ");
            area = PI_VAL * r * r; perim = 2.0 * PI_VAL * r;
            cout << "Area = "; print_num(area); cout << ", Circumference = "; print_num(perim); cout << "\n";
            g_ans = area;
        } else if (choice == 2) {
            a = read_double_expr("Length: "); b = read_double_expr("Width: ");
            area = a * b; perim = 2.0 * (a + b);
            cout << "Area = "; print_num(area); cout << ", Perimeter = "; print_num(perim); cout << "\n";
            g_ans = area;
        } else if (choice == 3) {
            a = read_double_expr("Side a: "); b = read_double_expr("Side b: "); c = read_double_expr("Side c: ");
            if (a + b <= c || a + c <= b || b + c <= a) { cout << "Error: Invalid triangle.\n"; continue; }
            s = 0.5 * (a + b + c);
            area = sqrt(s * (s - a) * (s - b) * (s - c));
            cout << "Area (Heron) = "; print_num(area); cout << ", Perimeter = "; print_num(a + b + c); cout << "\n";
            g_ans = area;
        } else if (choice == 4) {
            a = read_double_expr("Base a: "); b = read_double_expr("Base b: "); h = read_double_expr("Height h: ");
            area = 0.5 * (a + b) * h;
            cout << "Area = "; print_num(area); cout << "\n";
            g_ans = area;
        } else if (choice == 5) {
            b = read_double_expr("Base b: "); h = read_double_expr("Height h: "); a = read_double_expr("Slant side a: ");
            area = b * h; perim = 2.0 * (b + a);
            cout << "Area = "; print_num(area); cout << ", Perimeter = "; print_num(perim); cout << "\n";
            g_ans = area;
        } else if (choice == 6) {
            a = read_double_expr("Semi-major axis a: "); b = read_double_expr("Semi-minor axis b: ");
            area = PI_VAL * a * b;
            cout << "Area = "; print_num(area); cout << "\n";
            g_ans = area;
        } else if (choice == 7) {
            sub = read_int_range("Number of sides n (>= 3): ", 3, 10000);
            s = read_double_expr("Side length s: ");
            area = (double)sub * s * s / (4.0 * tan(PI_VAL / (double)sub));
            cout << "Area = "; print_num(area); cout << ", Perimeter = "; print_num((double)sub * s); cout << "\n";
            g_ans = area;
        } else if (choice == 8) {
            r = read_double_expr("Radius r: ");
            a = read_double_expr(g_deg_mode ? "Angle (deg): " : "Angle (rad): ");
            b = to_rad(a);
            area = 0.5 * r * r * b;
            cout << "Sector Area = "; print_num(area); cout << ", Arc Length = "; print_num(r * b); cout << "\n";
            g_ans = area;
        } else if (choice == 9) {
            r = read_double_expr("Radius r: ");
            vol = (4.0 / 3.0) * PI_VAL * r * r * r;
            area = 4.0 * PI_VAL * r * r;
            cout << "Volume = "; print_num(vol); cout << ", Surface Area = "; print_num(area); cout << "\n";
            g_ans = vol;
        } else if (choice == 10) {
            r = read_double_expr("Radius r: "); h = read_double_expr("Height h: ");
            vol = PI_VAL * r * r * h;
            area = 2.0 * PI_VAL * r * (r + h);
            cout << "Volume = "; print_num(vol); cout << ", Total Surface Area = "; print_num(area); cout << "\n";
            g_ans = vol;
        } else if (choice == 11) {
            r = read_double_expr("Radius r: "); h = read_double_expr("Height h: ");
            s = sqrt(r * r + h * h);
            vol = (1.0 / 3.0) * PI_VAL * r * r * h;
            area = PI_VAL * r * (r + s);
            cout << "Volume = "; print_num(vol); cout << ", Total Surface Area = "; print_num(area); cout << "\n";
            g_ans = vol;
        } else if (choice == 12) {
            a = read_double_expr("Length l: "); b = read_double_expr("Width w: "); h = read_double_expr("Height h: ");
            vol = a * b * h;
            area = 2.0 * (a * b + b * h + h * a);
            cout << "Volume = "; print_num(vol); cout << ", Surface Area = "; print_num(area); cout << "\n";
            g_ans = vol;
        } else if (choice == 13) {
            a = read_double_expr("Side a: ");
            vol = a * a * a; area = 6.0 * a * a;
            cout << "Volume = "; print_num(vol); cout << ", Surface Area = "; print_num(area); cout << "\n";
            g_ans = vol;
        } else if (choice == 14) {
            a = read_double_expr("Base area B: "); h = read_double_expr("Height h: ");
            vol = (1.0 / 3.0) * a * h;
            cout << "Volume = "; print_num(vol); cout << "\n";
            g_ans = vol;
        } else if (choice == 16) {
            x1 = read_double_expr("x1: "); y1 = read_double_expr("y1: ");
            x2 = read_double_expr("x2: "); y2 = read_double_expr("y2: ");
            a = sqrt((x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1));
            cout << "Distance = "; print_num(a); cout << "\n";
            cout << "Midpoint = ("; print_num(0.5 * (x1 + x2)); cout << ", "; print_num(0.5 * (y1 + y2)); cout << ")\n";
            if (fabs(x2 - x1) < EPS) cout << "Slope = undefined (vertical line)\n";
            else { cout << "Slope = "; print_num((y2 - y1) / (x2 - x1)); cout << "\n"; }
            g_ans = a;
        } else {
            x1 = read_double_expr("x1: "); y1 = read_double_expr("y1: ");
            x2 = read_double_expr("x2: "); y2 = read_double_expr("y2: ");
            x3 = read_double_expr("x3: "); y3 = read_double_expr("y3: ");
            area = 0.5 * fabs(x1 * (y2 - y3) + x2 * (y3 - y1) + x3 * (y1 - y2));
            cout << "Triangle Area = "; print_num(area); cout << "\n";
            g_ans = area;
        }
    }
}

void feat_sequences(void) {
    int choice;
    int a_i;
    int b_i;
    int k;
    double a;
    double d;
    double r;
    double n;
    double term;
    double sum;
    double y;

    while (1) {
        print_line_sep();
        cout << "17. SEQUENCES AND SERIES\n";
        print_line_sep();
        cout << " 1) Arithmetic Progression (AP)  5) Sum of cubes (1^3+..+n^3)\n";
        cout << " 2) Geometric Progression (GP)   6) Summation sum f(x)\n";
        cout << " 3) Sum of naturals (1..n)       7) Product prod f(x)\n";
        cout << " 4) Sum of squares (1^2+..+n^2)  0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 7);
        if (choice == 0) return;

        if (choice == 1) {
            a = read_double_expr("First term a: ");
            d = read_double_expr("Common difference d: ");
            n = (double)read_int_range("Number of terms n (>= 1): ", 1, 1000000);
            term = a + (n - 1.0) * d;
            sum = 0.5 * n * (2.0 * a + (n - 1.0) * d);
            cout << "nth term = "; print_num(term); cout << "\n";
            cout << "Sum S_n  = "; print_num(sum); cout << "\n";
            g_ans = sum;
        } else if (choice == 2) {
            a = read_double_expr("First term a: ");
            r = read_double_expr("Common ratio r: ");
            n = (double)read_int_range("Number of terms n (>= 1): ", 1, 1000000);
            term = a * pow(r, n - 1.0);
            if (fabs(r - 1.0) < EPS) sum = a * n;
            else sum = a * (pow(r, n) - 1.0) / (r - 1.0);
            cout << "nth term = "; print_num(term); cout << "\n";
            cout << "Sum S_n  = "; print_num(sum); cout << "\n";
            if (fabs(r) < 1.0) {
                cout << "Infinite sum S_inf = "; print_num(a / (1.0 - r)); cout << "\n";
            } else {
                cout << "Infinite sum diverges (|r| >= 1).\n";
            }
            g_ans = sum;
        } else if (choice == 3) {
            n = (double)read_int_range("Enter n (>= 0): ", 0, 1000000);
            sum = n * (n + 1.0) / 2.0;
            g_ans = sum;
            cout << "Sum = "; print_num(sum); cout << "\n";
        } else if (choice == 4) {
            n = (double)read_int_range("Enter n (>= 0): ", 0, 1000000);
            sum = n * (n + 1.0) * (2.0 * n + 1.0) / 6.0;
            g_ans = sum;
            cout << "Sum of squares = "; print_num(sum); cout << "\n";
        } else if (choice == 5) {
            n = (double)read_int_range("Enter n (>= 0): ", 0, 1000000);
            sum = (n * (n + 1.0) / 2.0);
            sum *= sum;
            g_ans = sum;
            cout << "Sum of cubes = "; print_num(sum); cout << "\n";
        } else {
            read_line("Enter f(x) (e.g. 1/x^2, 2*x+1): ", g_fx_buf, BUF_LEN);
            a_i = read_int_range("Start integer k_start: ", -10000, 10000);
            b_i = read_int_range("End integer k_end: ", a_i, a_i + 10000);
            sum = (choice == 6) ? 0.0 : 1.0;
            for (k = a_i; k <= b_i; k++) {
                if (!eval_fx((double)k, &y)) {
                    cout << "Error at x=" << k << ": " << g_expr_errmsg << "\n";
                    break;
                }
                if (choice == 6) sum += y;
                else sum *= y;
            }
            if (!g_expr_err) {
                g_ans = sum;
                cout << (choice == 6 ? "Summation = " : "Product = ");
                print_num(sum); cout << "\n";
            }
        }
    }
}

void feat_memory_settings(void) {
    int choice;
    double v;

    while (1) {
        print_line_sep();
        cout << "18. MEMORY AND SETTINGS\n";
        cout << "Current: M = "; print_num(g_memory);
        cout << " | ans = "; print_num(g_ans);
        cout << " | Mode = " << (g_deg_mode ? "DEG" : "RAD")
             << " | Prec = " << g_prec << "\n";
        print_line_sep();
        cout << " 1) M+ (Add value to M)     5) Store value in M\n";
        cout << " 2) M- (Sub value from M)    6) Toggle DEG / RAD\n";
        cout << " 3) MR (Recall M to ans)     7) Set decimal precision (1..12)\n";
        cout << " 4) MC (Clear M)             0) Back to Main Menu\n";
        choice = read_int_range("Choice: ", 0, 7);
        if (choice == 0) return;

        if (choice == 1) {
            v = read_double_expr("Value to add to M: ");
            g_memory += v;
            cout << "M = "; print_num(g_memory); cout << "\n";
        } else if (choice == 2) {
            v = read_double_expr("Value to subtract from M: ");
            g_memory -= v;
            cout << "M = "; print_num(g_memory); cout << "\n";
        } else if (choice == 3) {
            g_ans = g_memory;
            cout << "Recalled M -> ans = "; print_num(g_ans); cout << "\n";
        } else if (choice == 4) {
            g_memory = 0.0;
            cout << "Memory cleared (M = 0).\n";
        } else if (choice == 5) {
            g_memory = read_double_expr("New value for M: ");
            cout << "Stored M = "; print_num(g_memory); cout << "\n";
        } else if (choice == 6) {
            g_deg_mode = !g_deg_mode;
            cout << "Angle mode = " << (g_deg_mode ? "DEGREES" : "RADIANS") << "\n";
        } else {
            g_prec = read_int_range("Decimal precision (1..12): ", 1, 12);
            cout << "Precision set to " << g_prec << ".\n";
        }
    }
}

int main(void) {
    int choice;

    while (1) {
        print_line_sep();
        cout << "         ADVANCED MATHEMATICS CALCULATOR\n";
        cout << "  Mode: " << (g_deg_mode ? "DEG" : "RAD")
             << " | Prec: " << g_prec << " | ans: ";
        print_num(g_ans);
        cout << " | M: ";
        print_num(g_memory);
        cout << "\n";
        print_line_sep();
        cout << "  1) Basic Arithmetic         10) Complex Numbers\n";
        cout << "  2) Expression Evaluator     11) Statistics & Regression\n";
        cout << "  3) Trigonometry             12) Calculus & Numerical\n";
        cout << "  4) Logarithms & Exp         13) Number Bases & Bitwise\n";
        cout << "  5) Combinatorics & Prob     14) Unit Conversion\n";
        cout << "  6) Number Theory            15) Percentage & Finance\n";
        cout << "  7) Quadratic Solver         16) Geometry & Coordinates\n";
        cout << "  8) Linear Systems (<=10)    17) Sequences & Series\n";
        cout << "  9) Matrices (<=10x10)       18) Memory & Settings\n";
        cout << "  0) Exit\n";
        print_line_sep();

        choice = read_int_range("Select option (0-18): ", 0, 18);
        switch (choice) {
            case 0:  cout << "Goodbye!\n"; return 0;
            case 1:  feat_basic_arithmetic(); break;
            case 2:  feat_expression_eval();  break;
            case 3:  feat_trigonometry();     break;
            case 4:  feat_logs_exp();         break;
            case 5:  feat_combinatorics();    break;
            case 6:  feat_number_theory();    break;
            case 7:  feat_quadratic();        break;
            case 8:  feat_linear_system();    break;
            case 9:  feat_matrices();         break;
            case 10: feat_complex();          break;
            case 11: feat_statistics();       break;
            case 12: feat_calculus();         break;
            case 13: feat_bases_bitwise();    break;
            case 14: feat_unit_conversion();  break;
            case 15: feat_finance();          break;
            case 16: feat_geometry();         break;
            case 17: feat_sequences();        break;
            case 18: feat_memory_settings();  break;
            default: break;
        }
    }
    return 0;
}
